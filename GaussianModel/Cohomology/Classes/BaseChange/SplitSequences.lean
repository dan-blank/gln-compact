import GaussianModel.Cohomology.Classes.BaseChange.Sheaf
import GaussianModel.Cohomology.Classes.Sheaf.CohomologyInDegree

noncomputable section
namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology Finset

variable {k K : Type} [Field k] [Field K] {X : Variety k} {Y : Variety K} {Λ Λ' N U : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ']
  [Ring N] [Algebra k N] [Ring U] [Algebra k U] {E F G : X.Rep Λ} {g h : X.G}

namespace KoszulParts
variable (E) {σ : Type} [Fintype σ] (s : σ → X.Form) (g : X.G) (p : ℕ)

abbrev C := ∀ T : {T : Finset σ // #T = p}, E.Part (g + ∑ i ∈ T.1, (s i).deg)

variable {E s g p} in
def vals (c : C E s g p) : E.toMod.koszul s p := fun T => (c T).val

variable {E s g p} in
theorem mem_iff {x : E.toMod.koszul s p} : x ∈ (E.toMod.koszul s p).deg g ↔ ∃ c : C E s g p, vals c = x :=
  Mod.mem_pi.trans ⟨fun h => ⟨fun T => ⟨_, h T⟩, rfl⟩, fun ⟨c, e⟩ T => e ▸ (c T).mem⟩

variable {E s g p} in
theorem vals_injective : Injective (vals : C E s g p → _) := fun _ _ e => funext fun T => Part.ext (congrFun e T)

variable [LinearOrder σ]

def d : C E s g p →ₗ[Λ] C E s g (p + 1) where
  toFun c T := ⟨E.toMod.koszulD s p (vals c) T, Mod.mem_pi.1 ((E.toMod.koszulD s p).map_mem (mem_iff.2 ⟨c, rfl⟩)) T⟩
  map_add' b c := vals_injective ((E.toMod.koszulD s p).hom.map_add (vals b) (vals c))
  map_smul' r c := vals_injective (Mod.koszulD_koszulMap (E.op r) (vals c))

theorem zero_iff : E.KoszulExact s 0 g ↔ Injective (d E s g 0) := by
  refine ⟨fun H => (injective_iff_map_eq_zero _).2 fun c z => ?_, fun H x hx z => ?_⟩
  · obtain ⟨b, e⟩ := H _ (Mod.mem_koszul.1 (mem_iff.2 ⟨c, rfl⟩)) (Mod.koszulD_eq_zero.1 (congrArg vals z))
    exact vals_injective ((one_smul X.A _).symm.trans (Mod.smul_eq_zero_of_d (e.trans (one_smul ..).symm)))
  · obtain ⟨_, m, rfl⟩ := hx.exists_pad
    obtain ⟨c, rfl⟩ := mem_iff.1 m
    obtain rfl : c = 0 := (injective_iff_map_eq_zero _).1 H c (vals_injective (Mod.koszulD_eq_zero.2 z))
    exact ⟨0, (map_zero _).trans (map_zero (E.toMod.pad s 0)).symm⟩

theorem d_d (c : C E s g p) : d E s g (p + 1) (d E s g p c) = 0 := vals_injective (Mod.koszulD_koszulD (vals c))

theorem succ_iff : E.KoszulExact s (p + 1) g ↔ Exact (d E s g p) (d E s g (p + 1)) := by
  refine ⟨fun H c => ⟨fun z => ?_, fun ⟨b, e⟩ => e ▸ d_d E s g p b⟩, fun H x hx z => ?_⟩
  · obtain ⟨b, e⟩ := H _ (Mod.mem_koszul.1 (mem_iff.2 ⟨c, rfl⟩)) (Mod.koszulD_eq_zero.1 (congrArg vals z))
    obtain ⟨_, m, e⟩ := Mod.exists_preimage (E.toMod.koszulD s p) (mem_iff.2 ⟨c, rfl⟩)
      (by simpa only [one_smul] using Mod.exists_koszulD (e.trans (one_smul X.A _).symm))
    obtain ⟨b, rfl⟩ := mem_iff.1 m
    exact ⟨b, vals_injective e⟩
  · obtain ⟨_, m, rfl⟩ := hx.exists_pad
    obtain ⟨c, rfl⟩ := mem_iff.1 m
    obtain ⟨b, rfl⟩ := (H c).1 (vals_injective (Mod.koszulD_eq_zero.2 z))
    exact ⟨_, (Mod.pad_koszulD (vals b)).symm⟩

end KoszulParts

open KoszulParts in
theorem IsMap.koszulExact {φ : Λ →ₐ[k] N} {E' : X.Rep N} {u : E.toMod ⟶ E'.toMod} (c : IsMap φ E E' u) {σ : Type} [Fintype σ] [LinearOrder σ]
    {s : σ → X.Form} (e : ∀ p, E.KoszulExact s p g) (pr : ∀ T : Finset σ, Module.Projective Λ (E.Part (g + ∑ i ∈ T, (s i).deg))) (p : ℕ) :
    E'.KoszulExact s p g := by
  have _ (p) : Module.Projective Λ (C E s g p) := .of_equiv DFinsupp.linearEquivFunOnFintype
  let j (p) : C E s g p →ₛₗ[(φ : Λ →+* N)] C E' s g p :=
    ⟨⟨fun x T => c.part _ (x T), fun _ _ => funext fun _ => map_add ..⟩, fun r x => funext fun T => (c.part _).map_smulₛₗ r (x T)⟩
  have i (p) : Induces (φ : Λ →+* N) (j p) := (IsInduced.pi (fun _ => c.induced _) fun _ _ => rfl).induces
  have w (p x) : d E' s g p (j p x) = j _ (d E s g p x) := vals_injective (Mod.koszulD_koszulMap u (vals x))
  have con := exists_contraction (C := C E s g) (fun p => d E s g p) (fun p => (succ_iff E s g p).1 (e _)) (n := Fintype.card σ) fun p l =>
    ⟨fun _ _ => funext fun T => absurd (T.2 ▸ card_le_univ T.1) l.not_ge⟩
  clear_value j
  cases p with
  | zero =>
    obtain ⟨a, b, h⟩ := con 0
    obtain ⟨a', ha⟩ := (i _).exists_map (i _) a
    have l (x) : a (d E s g 0 x) = x := (zero_iff E s g).1 (e 0) (by simpa only [d_d, map_zero, add_zero] using h (d E s g 0 x))
    exact (zero_iff E' s g).2 (LinearMap.injective_of_comp_eq_id _ a' ((i 0).hom_ext fun x => by rw [LinearMap.comp_apply, w, ha, l]; rfl))
  | succ p =>
    obtain ⟨a, b, h⟩ := con p
    obtain ⟨a', ha⟩ := (i _).exists_map (i _) a
    obtain ⟨b', hb⟩ := (i _).exists_map (i _) b
    have l : d E' s g p ∘ₗ a' + b' ∘ₗ d E' s g (p + 1) = .id := (i _).hom_ext fun x => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, w, ha, hb, ← map_add, h, LinearMap.id_apply]
    exact (succ_iff E' s g p).2 fun x => ⟨fun z => ⟨a' x, by simpa [z] using congr($l x)⟩, fun ⟨y, e⟩ => e ▸ d_d E' s g p y⟩

theorem IsMap.regular {φ : Λ →ₐ[k] N} {E' : X.Rep N} {u : E.toMod ⟶ E'.toMod} (c : IsMap φ E E' u) (hh : X.Polarises h) (hg : X.Generated h)
    (r : E.Regular h g) (p : ∀ n : ℕ, Module.Projective Λ (E.Part (g + n • h))) : E'.Regular h g := by
  obtain ⟨_, S, rfl⟩ := hg.exists_fin
  refine (Mod.regular_iff S hh).2 fun n => c.koszulExact ((Mod.regular_iff S hh).1 r n) fun T => ?_
  rw [show g + n • S.deg + ∑ i ∈ T, (S.form i).deg = g + (n + #T) • S.deg by simp [add_smul, add_assoc]]
  exact p _

end RamanujanBound.Variety.Rep
