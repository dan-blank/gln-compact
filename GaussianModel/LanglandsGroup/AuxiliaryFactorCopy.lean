import GaussianModel.LanglandsGroup.Statement
import GaussianModel.Foundations.Limit.Blocks
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

noncomputable section
namespace LanglandsGroupTheory.Spectator
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Limit Filter Equiv Statement
open GaussianFoundations.Nullstellensatz (Family Term)

variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι} {V : ℕ → Type} {J : Type} {s : Site} {S T : Finset Site}

def blocks (g : Perm Site) : Perm Site := cell.permCongr (g.prodCongr (.refl _))

@[simp] theorem blocks_cell (g s t) : blocks g (cell (s, t)) = cell (g s, t) := by simp [blocks]

@[simp] theorem index_cell_eq_fst (p) : owner (cell p) = p.1 := by simp [owner]

theorem turn_mul (x y : Op L) (X : L.Sub ι) : turn (x * y).graph X = turn x.graph (turn y.graph X) := by
  ext; simp only [Op.mem_turn_graph, exists_exists_and_eq_and]; rfl

theorem turn_off {x : Op L} (u : IsUnit x) (i : Indep X x.graph) : turn x.graph X = X :=
  eq_of_le_of_rk_le (fun _ m => by obtain ⟨v, h, rfl⟩ := Op.mem_turn_graph.1 m; exact Op.apply_mem i h) ((Op.turnEmb u).rk_eq X).ge

variable (L) in
structure Turns where
  θ : Site → Op L
  unit (s : Site) : IsUnit (θ s)
  neutral (s : Site) : Neutral (θ s).graph
  on (s : Site) : On {x | owner x = s} (θ s).graph
  smul (g) (s : Site) : blocks g • θ s = θ (g s)

namespace Turns
variable (t : Turns L)

theorem commute (a b) : Commute (t.θ a) (t.θ b) := by
  obtain rfl | n := eq_or_ne a b
  · rfl
  refine ((Op.turn_graph (t.unit a)).1 (turn_off (t.unit a) ⟨_, t.on b, On.mono (t.on a) fun x h k => n (h.symm.trans k)⟩))

def prod (S : Finset Site) : Op L := S.noncommProd t.θ fun a _ b _ _ => t.commute a b

theorem prod_insert (n : s ∉ S) : t.prod (insert s S) = t.θ s * t.prod S := Finset.noncommProd_insert_of_notMem _ _ _ _ n

theorem prod_insert' (n : s ∉ S) : t.prod (insert s S) = t.prod S * t.θ s := Finset.noncommProd_insert_of_notMem' _ _ _ _ n

theorem isUnit (S) : IsUnit (t.prod S) := Finset.noncommProd_induction _ _ _ IsUnit (fun _ _ => .mul) isUnit_one fun s _ => t.unit s

def emb (S : Finset Site) : Emb L L := Op.turnEmb (t.isUnit S)

theorem mem {P : Class L} (h : ∀ s ∈ S, P (t.θ s).graph) (x : P X) : P (t.emb S X) :=
  P.turn (Finset.noncommProd_induction _ _ _ (fun x : Op L => P x.graph)
    (fun _ _ a b => by rw [Op.graph_mul]; exact P.relComp a b) (by rw [Op.graph_one]; exact P.relOfMat) h) x

theorem emb_of_le (o : On {x | owner x ∈ S} X) (l : S ⊆ T) : t.emb T X = t.emb S X := by
  rw [← Finset.union_eq_left.2 l]; clear l
  induction T using Finset.induction with
  | empty => simp
  | insert s T _ h =>
    rw [Finset.insert_union]
    by_cases m : s ∈ T ∪ S
    · rwa [Finset.insert_eq_of_mem m]
    simp only [emb, Op.turnEmb_apply] at h ⊢
    rw [t.prod_insert' m, turn_mul, turn_off (t.unit s) ⟨_, o, On.mono (t.on s) fun x e k => m (Finset.mem_union_right _ (e ▸ k))⟩, h]

def Merges (s : Site) (X : L.Sub ι) : Prop := On {x | owner x = s → x = plain s} (turn (t.θ s).graph X)

theorem exists_plain (n : Neutral X) (o : On {x | owner x ∈ S} X) (m : ∀ s ∈ S, t.Merges s X) :
    ∃ Y, Neutral Y ∧ ∀ᶠ T in atTop, along plain Y = t.emb T X := by
  have h (T) (l : T ⊆ S) : On {x | owner x ∈ S ∧ (owner x ∈ T → x = plain (owner x))} (t.emb S X) := by
    induction T using Finset.induction with
    | empty => simpa using t.mem (P := On {x | owner x ∈ S}) (fun s k => On.mono (t.on s) fun x e => show owner x ∈ S from e ▸ k) o
    | insert s T _ h =>
      obtain ⟨k, l⟩ := Finset.insert_subset_iff.1 l
      have := t.mem (S := S.erase s) (P := On {x | owner x = s → x = plain s})
        (fun a k => On.mono (t.on a) fun x e f => (Finset.ne_of_mem_erase k (e.symm.trans f)).elim) (m s k)
      rw [emb, Op.turnEmb_apply, ← turn_mul, ← t.prod_insert' (by simp), Finset.insert_erase k] at this
      exact On.mono (On.inter (h l) this) fun x p => ⟨p.1.1, fun e => (Finset.mem_insert.1 e).elim (fun e => e ▸ p.2 e) p.1.2⟩
  obtain ⟨g, e⟩ := Site.exists_extend S.countable_toSet plain.injective.injOn
  refine ⟨perm g⁻¹ (t.emb S X), (neutral_perm _).2 (t.mem (fun s _ => t.neutral s) n), (eventually_ge_atTop S).mono fun T l => ?_⟩
  rw [t.emb_of_le o l, along_eq (on_perm.2 (On.mono (h S le_rfl) fun x p => ?_)) e, perm_perm_inv]
  have : g⁻¹ x = owner x := Perm.inv_eq_iff_eq.2 ((p.2 p.1).trans (e _ p.1).symm)
  exact show g⁻¹ x ∈ (S : Set Site) from this ▸ p.1

end Turns

end LanglandsGroupTheory.Spectator
