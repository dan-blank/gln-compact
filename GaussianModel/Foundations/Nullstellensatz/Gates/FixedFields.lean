import GaussianModel.Foundations.Nullstellensatz.Gates.Traces
import GaussianModel.Foundations.Nullstellensatz.Flat.Main
import GaussianModel.Foundations.Existence.Constants.Field
import GaussianModel.Foundations.Existence.Constants.PackingsAndExchanges
import GaussianModel.Foundations.Existence.RationalFamilies.Embeddings

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Galois Existence Existence.Model

variable {R N N' : Type} [Field R] [Hermitian N] [Hermitian N'] {S T : Set Site} {a b : Big R} {P P' H : Subgroup (Big R)} {φ φ' : Big R → ℂ}
  {u : Big R → N} {u' : Big R → N'} {g : Perm Site}

theorem Within.inter {γ : Aut R} (h : Within S γ) (k : Within T γ) : Within (S ∩ T) γ := by
  classical
  refine ⟨fun x p n => (not_and_or.1 n).elim (h.1 x p) (k.1 x p), fun x z => ?_⟩
  rw [← x.filter_add_filter_not (·.1 ∈ S), map_add, k.2 _ fun p m => by simpa [Finsupp.filter_apply] using fun n => z p ⟨n, m⟩, h.2 _ fun p m => by simp [m]]

theorem exists_small (c : S.Countable) (g : Perm Site) :
    ∃ (h : Perm Site) (T : Set Site), T.Countable ∧ (∀ s ∉ T, h s = s) ∧ (∀ s ∈ T, g s ≠ s) ∧ ∀ s ∈ S, h s = g s := by
  classical
  let T := {s | g s ≠ s ∧ ∃ t ∈ S, g.SameCycle t s}
  refine ⟨.ofSubtype (g.subtypePerm (p := (· ∈ T)) (by simp [T])), T, (c.biUnion fun t _ => Set.countable_range fun n : ℤ => (g ^ n) t).mono
    fun s ⟨_, t, m, e⟩ => Set.mem_biUnion m e, fun _ => Perm.ofSubtype_apply_of_not_mem _, fun _ h => h.1, fun s m => ?_⟩
  by_cases k : s ∈ T
  exacts [Perm.ofSubtype_apply_of_mem _ k, (Perm.ofSubtype_apply_of_not_mem _ k).trans (not_not.1 fun n => k ⟨n, s, m, .rfl⟩).symm]

theorem IsModel.exists_embeds (m : IsModel P φ u) (r : IsRep (small P) φ u') (e : ∀ g, ∀ a ∈ small P, move g (u' a) = u' (moved g a)) :
    ∃ j : Embeds N N', ∀ a ∈ small P, j (u a) = u' a := by
  obtain ⟨f, t, q⟩ := m.exists_hom r m.spans
  exact ⟨⟨f, t, fun g x => eq_of_spans (m.spans x) (f.comp (move (N := N) g).toStarAlgHom) ((move (N := N') g).toStarAlgHom.comp f) (by simp [t]) (by simp [t])
    (Set.forall_mem_image.2 fun a h => by simp [m.move_eq g h, q a h, q _ (m.trace.moved h g), e g a h])⟩, q⟩

theorem small_mono (l : P ≤ P') : small P ≤ small P' := fun _ h => ⟨l h.1, h.2⟩

theorem IsModel.exists_over (m : IsModel (tri R) plain u) (m' : IsModel P φ u') (l : tri R ≤ P) : ∃ j : Embeds N N', ∀ a ∈ small (tri R), j (u a) = u' a :=
  m.exists_embeds (m'.toIsRep.mono (small_mono l) fun a h => by
    unfold plain; split_ifs with o; exacts [tri_eq_one h.1 o ▸ m'.trace.char.one, m'.trace.zero o]) fun g _ h => m'.move_eq g (small_mono l h)

variable [Constants N] [Constants N']

theorem image_le_graphOf {κ : Type} [Fintype κ] {f : Matrix _ κ N} {x : N} : image f ≤ graphOf x ↔ ∀ j, f (.inr ()) j = x * f (.inl ()) j := by
  refine ⟨fun l j => ?_, fun e => le_of_eq_of_le (congrArg image ?_) (image_mul_le _ (.of fun _ => f (.inl ())))⟩
  · have := image_le_kernel.1 (l.trans ((image_le_kernel (g := .of fun _ : Unit => Sum.elim (fun _ => -x) fun _ => 1)).2 (by ext; simp [Matrix.mul_apply])))
    symm; simpa [Matrix.mul_apply, neg_add_eq_zero] using congrFun₂ this () j
  ext (_ | _) <;> simp [Matrix.mul_apply, e]

theorem graphOf_comp (x y : N) : ∀ a b c, Sum.elim a b ∈ graphOf y → Sum.elim b c ∈ graphOf x → Sum.elim a c ∈ graphOf (x * y) :=
  comp_iff.2 <| le_of_forall_le fun A => by rw [← image_proj A, le_inf_iff]; simp +contextual [image_le_comap, image_le_graphOf, -image_proj, mul_assoc]

variable (H u) in
def graphs (γ : Aut R) : (k N).Sub (Unit ⊕ Unit) := graphOf (u (Function.invFunOn Prod.fst H γ))

variable (R) in
def sign (p : Pt) : Big R := (1, negate p, -1)

theorem sign_mul_self (p) : sign R p * sign R p = 1 := by simp [sign]

namespace IsModel
variable (m : IsModel P φ u)
include m

section
variable (l : H ≤ small P) (o : ∀ a ∈ H, a.1 = 1 → φ a = 1)
include l o

theorem graphs_eq (h : a ∈ H) : graphs H u a.1 = graphOf (u a) :=
  let ⟨b, e⟩ := Function.invFunOn_pos (f := Prod.fst) (s := (H : Set (Big R))) ⟨a, h, rfl⟩
  congrArg _ (m.eq (l b) (l h) m.trace.char.one (o _ (mul_mem (inv_mem b) h) (by simp [e])))

theorem represents (w : ∀ a ∈ H, ∀ S, Within S a.1 → a ∈ sited S) : Represents (H.map (.fst ..)) (graphs H u) where
  iso := by rintro _ ⟨a, h, rfl⟩; exact (m.graphs_eq l o h).symm ▸ isPacking_graphOf (rank_of_isUnit (m.isUnit (l h)))
  mul := by
    rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩
    simp only [MonoidHom.coe_fst]
    rw [← Prod.fst_mul, m.graphs_eq l o h, m.graphs_eq l o k, m.graphs_eq l o (mul_mem h k), ← m.mul (l h) (l k)]
    exact graphOf_comp _ _
  on := by
    rintro _ S ⟨a, h, rfl⟩ s
    obtain ⟨T, c, t⟩ := (l h).2
    exact (m.graphs_eq l o h).symm ▸ on_graphOf (alg_mono Set.inter_subset_left (m.mem_alg (l h) (c.mono Set.inter_subset_right) (w a h _ (s.inter t.1))))

end

end IsModel

end GaussianFoundations.Nullstellensatz.Gates
