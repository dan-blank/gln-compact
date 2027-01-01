import GaussianModel.Foundations.Categories.StrictConstants.Realisation
import GaussianModel.Foundations.Categories.FirstLimit.Distance
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Statement Bridge Lin.Sub
open GaussianFoundations.Sheaf (sat sheaf H0 H1)
variable {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] {E E' W W' : D}
  {L : Lin} [World L] {κ ν : Type} [Finite κ] [Finite ν] {c : Chart L W} {F F' X Y Y' : SumSubobject W κ}

theorem chart_ext {c c' : Chart L W} (h : ∀ {κ : Type} [Finite κ] (X : SumSubobject W κ), c X = c' X) : c = c' := by
  obtain ⟨⟨⟨⟩⟩⟩ := c; obtain ⟨⟨⟨⟩⟩⟩ := c'; congr; funext _ _ X; exact h X

theorem chart_inf_ker (f : Mat κ ν) : c (X ⊓ ker f) = c X ⊓ ker f := by simp

structure Keeps (c : Chart L W) : Prop where
  bdl {κ : Type} [Finite κ] (X : SumSubobject W κ) : Bdl (c X)
  ht_eq {κ : Type} [Finite κ] {X : SumSubobject W κ} : Sat X ⊤ → ht (c X) = -dgr X
  h0_eq {κ : Type} [Finite κ] {X' X : SumSubobject W κ} {E : D} : Sat X' ⊤ → Sat X ⊤ → IsQuot X' X E → ∀ w, h0 (c X') (c X) w = h₀ E w

theorem bundle_quot (s : Sat Y' ⊤) (q : IsQuot Y' Y E) : IsBundle E := q.bundle_iff.2 (s.mono q.le le_top)
theorem sat_self (X : SumSubobject W κ) : Sat X X := ⟨le_rfl, fun _ l k _ => l.antisymm k ▸ le_rfl⟩
theorem sat_push (s : Sat X ⊤) (u : W ⟶ W') [IsIso u] : Sat (push u X) ⊤ := by simpa using s.push u

namespace Keeps
variable (h : Keeps c)
include h

theorem pull (u : W' ⟶ W) [IsIso u] : Keeps (c.pull u) :=
  ⟨fun _ => h.bdl _, fun s => by simpa using h.ht_eq (sat_push s u), fun s t q => h.h0_eq (sat_push s u) (sat_push t u) (q.push u)⟩

theorem neutral (d : dgr X = 0) : Neutral (c X) := ⟨h.bdl X, by simp [h.ht_eq (sat_top_of_dgr_eq_zero c.spec.const d), d]⟩

end Keeps

variable [Sheaves L] {G G' : L.Sheaf κ}

inductive Match (c : Chart L W) : SumSubobject W κ → L.Sheaf κ → Prop
  | mk {ν : Type} [Finite ν] {Y : SumSubobject W ν} (f : Mat ν κ) : Sat Y ⊤ → Match c (Y.map f) ((sheaf (c Y)).map f)

theorem map_fibre {L : Lin} {α β : Type} [Finite α] [Finite β] (X : L.Sub α) (Y : L.Sub β) (f f') (g : Mat κ ν) :
    (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst)).map (f.comp .fst) = X.map f ⊓ (Y.map f').comap g := by
  ext x; simp only [mem_map, Lin.Sub.mem_inf, mem_prod, mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩

namespace Match

theorem of_sat (s : Sat X ⊤) : Match c X (sheaf (c X)) := by simpa using mk (c := c) (1 : Mat κ κ) s
theorem map (m : Match c F G) (f : Mat κ ν) : Match c (F.map f) (G.map f) := by obtain ⟨g, s⟩ := m; simp only [Lin.Sub.map_map]; exact mk _ s

variable (h : Keeps c) (m : Match c F G)
include h m

theorem fibre {F' G'} (m' : Match c F' G') (g : Mat κ ν) : Match c (F ⊓ F'.comap g) (G ⊓ G'.comap g) := by
  obtain ⟨f, s⟩ := m; obtain ⟨f', s'⟩ := m'
  rw [← map_fibre, ← map_fibre, ← Sheaf.sheaf_prod (h.bdl _) (h.bdl _), ← Sheaf.sheaf_ker, ← c.map_prod, ← Sheaf.sheaf_inf (h.bdl _) (by in_class),
    ← chart_inf_ker]
  exact mk _ (c.sat_inf_ker ((s.comap_top _).inf_top (s'.comap_top _)) _)

theorem inf (m' : Match c F' G') : Match c (F ⊓ F') (G ⊓ G') := by simpa using m.fibre h m' 1
theorem comap (f : Mat ν κ) : Match c (F.comap f) (G.comap f) := by simpa using (of_sat (sat_self ⊤)).fibre h m f
theorem inf_ker (f : Mat κ ν) : Match c (F ⊓ ker f) (G ⊓ ker f) := by simpa using m.fibre h (of_sat (sat_bot c.spec.bundle ⊤)) f
theorem sat_eq : sat G = c F := by obtain ⟨f, s⟩ := m; simp [h.bdl]

theorem height_eq : Sheaf.height G = -dgr F := by
  obtain @⟨_, _, Y, f, s⟩ := m
  rw [Sheaf.height_map_sheaf _ (h.bdl _), ← chart_inf_ker, h.ht_eq (c.sat_inf_ker s f), h.ht_eq s, ← size_exact degree f Y]; ring

theorem le (m' : Match c F' G') (l : F ≤ F') : G ≤ G' :=
  have k := inf_eq_left.2 l ▸ m.inf h m'
  inf_eq_left.1 (Sheaf.eq_of_le inf_le_left (by rw [m.sat_eq h, k.sat_eq h]) (by rw [m.height_eq h, k.height_eq h]))

theorem unique (m' : Match c F G') : G = G' := (m.le h m' le_rfl).antisymm (m'.le h m le_rfl)

theorem H0_eq (q : IsQuot ⊥ F E) (w) : H0 ⊥ G w = h₀ E w := by
  obtain @⟨_, _, Y, f, s⟩ := m
  rw [Sheaf.H0_map_sheaf f (h.bdl _), ← chart_inf_ker]
  refine h.h0_eq (c.sat_inf_ker s f) s ⟨inf_le_left, ?_⟩ w
  obtain ⟨A, g, i, rfl⟩ := exists_im Y
  obtain ⟨B, g', p, i', e, _, z⟩ := q.out
  obtain ⟨u, _, e⟩ := exists_epi ⟨i', e.trans (map_im ..)⟩
  exact ⟨A, g, u ≫ p, i, rfl, inferInstance, fun a => by simp [z, ← ev_app, funext e]⟩

theorem H1_eq (q : IsQuot ⊥ F E) (w) : H1 ⊥ G w = h₁ E w := by
  simp [H1, h₁_eq (bundle_quot (sat_bot c.spec.bundle _) q), m.H0_eq h q, m.sat_eq h, m.height_eq h, q.size rank, q.size degree]; ring

end Match

variable {C : Constants L} {I : Type} {A : I → L.Sub Unit} (σ : Sections C A)

def Reads (c : Chart L W) (F : SumSubobject W κ) (Y : ∀ k, SumSubobject W (Fin k × κ)) : Prop := ∃ G, Match c F G ∧ σ.Dom G ∧ ∀ k, c (Y k) = σ.Γ k G

def Holds (X : L.Sub ν) (f : Mat ν κ) (Y : ∀ k, L.Sub (Fin k × κ)) : Prop := σ.Dom ((sheaf X).map f) ∧ ∀ k, Y k = σ.Γ k ((sheaf X).map f)

variable {σ} {Y Y' : ∀ k, SumSubobject W (Fin k × κ)}

theorem Reads.const (s : Sat X ⊤) (k : C (c X)) (o : On σ.sitesᶜ (c X)) : Reads σ c X fun _ => X.right _ :=
  ⟨_, .of_sat s, σ.dom_const k o, by simp [σ.Γ_const _ k o]⟩

variable (h : Keeps c)
include h

theorem Reads.inf : Reads σ c F Y → Reads σ c F' Y' → Reads σ c (F ⊓ F') fun k => Y k ⊓ Y' k := fun ⟨_, m, d, e⟩ ⟨_, m', d', e'⟩ =>
  ⟨_, m.inf h m', σ.Dom.inf d d', by simp [e, e', σ.Γ_inf _ d d']⟩

theorem Reads.comap (f : Mat ν κ) : Reads σ c F Y → Reads σ c (F.comap f) fun k => (Y k).comap (f.right _) := fun ⟨_, m, d, e⟩ =>
  ⟨_, m.comap h f, σ.Dom.comap d, by simp [e, σ.Γ_comap _ f d]⟩

theorem Reads.map (f : Mat κ ν) (i : F ⊓ ker f = ⊥) : Reads σ c F Y → Reads σ c (F.map f) fun k => (Y k).map (f.right _) := fun ⟨_, m, d, e⟩ =>
  ⟨_, m.map f, σ.Dom.map d, by simp [e, σ.Γ_map_of_injective f d (by rw [← Sheaf.sat_eq_bot, (m.inf_ker h f).sat_eq h, i, c.map_bot])]⟩

end GaussianFoundations.Cat.Frames
