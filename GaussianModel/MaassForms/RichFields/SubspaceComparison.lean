import GaussianModel.MaassForms.RichFields.CompleteLattice
import GaussianModel.MaassForms.RichFields.CauchyCriterion

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Equiv
variable {L L' : Lin} [Sited L] [Sited L'] {ι κ : Type} [Finite ι] [Finite κ] {S T U : Set Site} {g : Perm Site}

def IndepOver (S : Set Site) (X : L.Sub ι) (Y : L.Sub κ) : Prop := ∃ T, On (S ∪ T) X ∧ On (S ∪ Tᶜ) Y

def freshPerms (S : Set Site) : Filter (Perm Site) :=
  .ofCountableInter {p | ∀ᶠ A in Site.large, ∀ g : Perm Site, (∀ s ∈ S, g s = s) → (∀ s ∈ A, g s ∈ A → s ∈ S) → g ∈ p}
    (fun _ c h => ((eventually_countable_ball c).2 fun _ m => (h m).out).mono fun _ h g a b p m => h p m g a b)
    fun _ _ h l => h.out.mono fun _ h g a b => l (h g a b)

theorem eventually_freshPerms {p : Perm Site → Prop} : (∀ᶠ g in freshPerms S, p g) ↔
    ∀ᶠ A in Site.large, ∀ g : Perm Site, (∀ s ∈ S, g s = s) → (∀ s ∈ A, g s ∈ A → s ∈ S) → p g := .rfl

instance : CountableInterFilter (freshPerms S) := countableInter_ofCountableInter ..

theorem freshPerms_neBot (hS : S.Countable) : (freshPerms S).NeBot := forall_mem_nonempty_iff_neBot.1 fun p m => by
  obtain ⟨A, c, h⟩ := Site.exists_large ((eventually_freshPerms (p := (· ∈ p))).1 m)
  obtain ⟨g, a, b⟩ := exists_copy (T := A \ S) hS (c.mono fun _ h => h.1) c Set.disjoint_sdiff_right
  exact ⟨g, h g a fun s m n => by_contra fun k => Set.disjoint_left.1 b n ⟨s, ⟨m, k⟩, rfl⟩⟩

theorem eventually_fix (S : Set Site) : ∀ᶠ g in freshPerms S, ∀ s ∈ S, g s = s :=
  eventually_freshPerms.2 (.of_forall fun _ _ h _ => h)

theorem exists_freshPerm (hS : S.Countable) {p : Perm Site → Prop} (h : ∀ᶠ g in freshPerms S, p g) : ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ p g :=
  have := freshPerms_neBot hS; ((eventually_fix S).and h).exists

section
variable {X : L.Sub ι} {Y : L.Sub κ}

theorem eventually_on_off (S : Set Site) (hT : T.Countable) (X : L.Sub ι) : ∀ᶠ g in freshPerms S, On (S ∪ Tᶜ) (perm g X) :=
  eventually_freshPerms.2 <| ((eventually_on X).and (Site.eventually_subset hT)).mono fun A h g a b => On.mono (On.image h.1 g) (by
    rintro _ ⟨s, m, rfl⟩; have := @h.2 (g s); grind)

theorem _root_.GaussianFoundations.On.indepOver (hX : On T X) (hY : On U Y) (h : T ∩ U ⊆ S) : IndepOver S X Y :=
  ⟨T, On.inr hX, On.mono hY fun s m => or_iff_not_imp_right.2 fun n => h ⟨not_not.1 n, m⟩⟩

namespace IndepOver

@[symm] theorem symm : IndepOver S X Y → IndepOver S Y X := fun ⟨T, a, b⟩ => ⟨Tᶜ, b, by rwa [compl_compl]⟩
theorem of_left (h : On S X) : IndepOver S X Y := On.indepOver h (on_univ Y) (by simp)
theorem mono (h : IndepOver S X Y) (l : S ⊆ T) : IndepOver T X Y := let ⟨_, a, b⟩ := h; On.indepOver a b (by grind)

theorem image (h : IndepOver S X Y) (g : Perm Site) : IndepOver (g '' S) (perm g X) (perm g Y) :=
  let ⟨_, a, b⟩ := h; On.indepOver (On.image a g) (On.image b g) (by rw [← Set.image_inter g.injective]; exact Set.image_mono (by grind))

theorem exists_countable (h : IndepOver S X Y) : ∃ T U : Set Site, T.Countable ∧ U.Countable ∧ Disjoint S T ∧ Disjoint S U ∧ Disjoint T U ∧
    On (S ∪ T) X ∧ On (S ∪ U) Y := by
  obtain ⟨A, a, b⟩ := h
  obtain ⟨T, t, c, a⟩ := On.exists_countable a
  obtain ⟨U, u, d, b⟩ := On.exists_countable b
  exact ⟨T \ S, U \ S, c.mono (by grind), d.mono (by grind), by grind, by grind, by grind, On.mono a (by grind), On.mono b (by grind)⟩

theorem exists_conj (hS : S.Countable) (h : IndepOver S X Y) (hg : ∀ s ∈ S, g s = s) (h' : IndepOver S X (perm g Y)) :
    ∃ k : Perm Site, (∀ s ∈ S, k s = s) ∧ perm k X = X ∧ perm k Y = perm g Y := by
  obtain ⟨T, U, c, d, -, u, v, a, b⟩ := h.exists_countable
  obtain ⟨A, a', b'⟩ := h'
  have inj s (m : g s ∈ S) : s ∈ S := g.injective (hg _ m) ▸ m
  obtain ⟨k, x, y⟩ := Site.exists_glue₂ (S := S ∪ T ∩ A) (T := U \ g ⁻¹' A) (hS.union (c.mono (by grind))) (d.mono (by grind)) 1 g (by grind)
    (by simp only [Perm.coe_one, Set.image_id]; grind)
  exact ⟨k, fun s m => x s (.inl m), On.fixed (On.inter a a') fun s m => x s (by grind),
    On.congr (On.inter b (on_perm.1 b')) fun s m => by have := x s; have := y s; simp only [Perm.one_apply] at *; grind⟩

end IndepOver

@[simp] theorem indepOver_empty : IndepOver ∅ X Y ↔ Indep X Y := by simp [IndepOver, Indep]
theorem eventually_indepOver (S : Set Site) (X : L.Sub ι) (Y : L.Sub κ) : ∀ᶠ g in freshPerms S, IndepOver S X (perm g Y) :=
  let ⟨T, c, o⟩ := exists_on X; (eventually_on_off S c Y).mono fun _ h => ⟨T, On.inr o, h⟩

theorem exists_indepOver (hS : S.Countable) (X : L.Sub ι) (Y : L.Sub κ) : ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ IndepOver S X (perm g Y) :=
  exists_freshPerm hS (eventually_indepOver S X Y)

end

def excessOver₂ (S : Set Site) (X Y : L.Sub ι) : ℝ :=
  exc X (perm (Classical.epsilon fun g : Perm Site => (∀ s ∈ S, g s = s) ∧ IndepOver S X (perm g Y)) Y)

def distOver (S : Set Site) (X Y : L.Sub ι) : ℝ := excessOver₂ S X Y + excessOver₂ S Y X

variable {X Y X' Y' : L.Sub ι}

@[simp] theorem excessOver₂_nonneg (S : Set Site) (X Y : L.Sub ι) : 0 ≤ excessOver₂ S X Y := exc_nonneg ..
@[simp] theorem distOver_nonneg (S : Set Site) (X Y : L.Sub ι) : 0 ≤ distOver S X Y := add_nonneg (by simp) (by simp)
variable (hS : S.Countable)
include hS

theorem excOver_eq (hg : ∀ s ∈ S, g s = s) (i : IndepOver S X (perm g Y)) : excessOver₂ S X Y = exc X (perm g Y) := by
  obtain ⟨a, b⟩ := Classical.epsilon_spec (exists_indepOver hS X Y)
  rw [excessOver₂]; generalize Classical.epsilon (α := Perm Site) _ = h at a b
  obtain ⟨k, -, x, y⟩ := b.exists_conj hS (g := g * h⁻¹) (fun s m => by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 (a s m).symm, hg s m])
    (by simpa [perm_mul] using i)
  rw [← (perm k).excess_hom_eq, x, y, perm_mul, perm_inv_perm]

theorem IndepOver.excOver_eq (i : IndepOver S X Y) : excessOver₂ S X Y = exc X Y := by
  simpa using Maass.excOver_eq hS (g := 1) (X := X) (Y := Y) (by simp) (by simpa using i)

theorem eventually_excessOver₂ (X Y : L.Sub ι) : ∀ᶠ g in freshPerms S, excessOver₂ S X Y = exc X (perm g Y) := by
  filter_upwards [eventually_fix S, eventually_indepOver S X Y] with g using excOver_eq hS

theorem excessOver₂_perm_right (hg : ∀ s ∈ S, g s = s) (X Y : L.Sub ι) : excessOver₂ S X (perm g Y) = excessOver₂ S X Y := by
  obtain ⟨h, a, b⟩ := exists_indepOver hS X (perm g Y)
  rw [excOver_eq hS a b, excOver_eq hS (g := h * g) (by simp +contextual [a, hg]) (by rwa [perm_mul]), perm_mul]

theorem excessOver₂_image (g : Perm Site) (X Y : L.Sub ι) : excessOver₂ (g '' S) (perm g X) (perm g Y) = excessOver₂ S X Y := by
  obtain ⟨h, a, b⟩ := exists_indepOver hS X Y
  rw [excOver_eq hS a b, excOver_eq (hS.image g) (g := g * h * g⁻¹) (by rintro _ ⟨s, m, rfl⟩; simp [a s m]) (by simpa [perm_mul] using b.image g)]
  simp [perm_mul]

theorem excessOver₂_perm_left (hg : ∀ s ∈ S, g s = s) (X Y : L.Sub ι) : excessOver₂ S (perm g X) Y = excessOver₂ S X Y := by
  rw [← excessOver₂_image hS g X Y, Site.image_of_fix hg, excessOver₂_perm_right hS hg]

private theorem of_fresh {p : Prop} (h : ∀ᶠ _ in freshPerms S, p) : p := (exists_freshPerm hS h).choose_spec.2

theorem excessOver₂_le_add (X Y X' Y' : L.Sub ι) : excessOver₂ S X Y ≤ exc X X' + excessOver₂ S X' Y' + exc Y' Y := of_fresh hS <| by
  filter_upwards [eventually_excessOver₂ hS X Y, eventually_excessOver₂ hS X' Y'] with g a b
  linarith [excess_triangle₄ X X' (perm g Y), excess_triangle₄ X' (perm g Y') (perm g Y), (perm g).excess_hom_eq Y' Y]

theorem IndepOver.distOver_eq (i : IndepOver S X Y) : distOver S X Y = dist X Y := by
  rw [distOver, i.excOver_eq hS, i.symm.excOver_eq hS, dist_eq_excess_add_excess]
theorem distOver_of_on_left (h : On S X) (Y : L.Sub ι) : distOver S X Y = dist X Y := (IndepOver.of_left h).distOver_eq hS
theorem distOver_perm_left (hg : ∀ s ∈ S, g s = s) (X Y : L.Sub ι) : distOver S (perm g X) Y = distOver S X Y := by
  simp only [distOver, excessOver₂_perm_left hS hg, excessOver₂_perm_right hS hg]
theorem distOver_perm_right (hg : ∀ s ∈ S, g s = s) (X Y : L.Sub ι) : distOver S X (perm g Y) = distOver S X Y := by
  simp only [distOver, excessOver₂_perm_left hS hg, excessOver₂_perm_right hS hg]
theorem distOver_eq (hg : ∀ s ∈ S, g s = s) (i : IndepOver S X (perm g Y)) : distOver S X Y = dist X (perm g Y) := by
  rw [← i.distOver_eq hS, distOver_perm_right hS hg]
theorem eventually_distOver (X Y : L.Sub ι) : ∀ᶠ g in freshPerms S, distOver S X Y = dist X (perm g Y) := by
  filter_upwards [eventually_fix S, eventually_indepOver S X Y] with g using distOver_eq hS
theorem distOver_eq_zero : distOver S X Y = 0 ↔ X = Y ∧ On S X := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, o⟩; simp [distOver_of_on_left hS o]⟩
  obtain ⟨g, a, i⟩ := exists_indepOver hS X Y
  rw [distOver_eq hS a i, dist_eq_zero] at h
  obtain ⟨T, x, y⟩ := i
  have o : On S X := On.mono (On.inter x (h ▸ y)) (by grind)
  exact ⟨(perm g).eq_iff.1 ((On.fixed o a).trans h), o⟩

theorem continuous_excessOver₂ {α : Type*} [TopologicalSpace α] {X Y : α → L.Sub ι} (x : Continuous X) (y : Continuous Y) :
    Continuous fun a => excessOver₂ S (X a) (Y a) := by
  suffices c : Continuous fun p : L.Sub ι × L.Sub ι => excessOver₂ S p.1 p.2 from (c.comp (x.prodMk y) :)
  refine (LipschitzWith.of_le_add_mul' 2 fun p q => ?_).continuous
  have : dist p.1 q.1 ≤ dist p q := le_max_left ..
  have : dist p.2 q.2 ≤ dist p q := le_max_right ..
  linarith [excessOver₂_le_add hS p.1 p.2 q.1 q.2, excess_le_dist₂ p.1 q.1, excess_le_dist₂ q.2 p.2, dist_comm p.2 q.2]

theorem continuous_distOver {α : Type*} [TopologicalSpace α] {X Y : α → L.Sub ι} (x : Continuous X) (y : Continuous Y) :
    Continuous fun a => distOver S (X a) (Y a) := (continuous_excessOver₂ hS x y).add (continuous_excessOver₂ hS y x)

variable {α : Type*} {l : Filter α} {X : α → L.Sub ι}

variable [l.NeBot] [Complete L]

end Maass
