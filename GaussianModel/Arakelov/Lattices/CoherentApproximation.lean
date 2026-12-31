import GaussianModel.Arakelov.Lattices.KernelCokernelMass

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function Submodule
open scoped ENNReal
variable [Ground] {ι J : Type} {U U' X X' Y : Submodule Tame (J →₀ Tame)} {S : Set Site} {g : Equiv.Perm Site} {u : J →₀ Tame} {φ : Tame →+* Tame}

def copy (φ : Tame →+* Tame) (U : Submodule Tame (J →₀ Tame)) : Submodule Tame (J →₀ Tame) := .span _ (Finsupp.mapRange φ φ.map_zero '' U)

@[gcongr] theorem copy_mono (h : U' ≤ U) : copy φ U' ≤ copy φ U := span_mono (Set.image_mono h)

theorem copy_span (s : Set (J →₀ Tame)) : copy φ (span _ s) = span _ (Finsupp.mapRange φ φ.map_zero '' s) :=
  let f : (J →₀ Tame) →ₛₗ[φ] J →₀ Tame := Finsupp.mapRange.linearMap φ.toSemilinearMap
  le_antisymm (span_le.2 (image_span_subset_span f s)) (span_mono (Set.image_mono subset_span))

scoped instance movesModules : MulAction (Equiv.Perm Site) (Submodule Tame (J →₀ Tame)) where
  smul g U := ⟨U.toAddSubmonoid.comap (DistribSMul.toAddMonoidHom _ g⁻¹), fun a u h => by
    have := U.smul_mem (g⁻¹ • a) (x := g⁻¹ • u) h
    rwa [show (g⁻¹ • a) • g⁻¹ • u = g⁻¹ • a • u from Finsupp.ext fun _ => (smul_mul' ..).symm] at this⟩
  one_smul U := Submodule.ext fun u => show (1 : Equiv.Perm Site)⁻¹ • u ∈ U ↔ _ by simp
  mul_smul g h U := Submodule.ext fun u => show (g * h)⁻¹ • u ∈ U ↔ h⁻¹ • g⁻¹ • u ∈ U by simp [mul_smul]

theorem mem_moved : u ∈ g • U ↔ g⁻¹ • u ∈ U := .rfl

theorem moved_eq : g • U = copy (MulSemiringAction.toRingHom _ _ g) U :=
  le_antisymm (fun u h => subset_span ((Set.mem_image ..).2 ⟨_, mem_moved.1 h, smul_inv_smul g u⟩)) (span_le.2 (Set.image_subset_iff.2 fun u h => show g⁻¹ • g • u ∈ U by simpa))

theorem moved_span (s : Set (J →₀ Tame)) : g • span Tame s = span _ ((g • ·) '' s) := moved_eq.trans (copy_span s)

theorem moved_sup : g • (X ⊔ Y) = g • X ⊔ g • Y := by rw [← X.span_eq, ← Y.span_eq]; simp only [← span_union, moved_span, Set.image_union]

theorem lies_sup (h : Lies S X) (k : Lies S Y) : Lies S (X ⊔ Y) := (lies_prod.2 ⟨h, k⟩).of (by simp +contextual [moved_sup])
theorem lies_inf (h : Lies S X) (k : Lies S Y) : Lies S (X ⊓ Y) := (lies_prod.2 ⟨h, k⟩).of fun _ e => congr(($e).1 ⊓ ($e).2)
theorem lies_bot : Lies S (⊥ : Submodule Tame (J →₀ Tame)) := .of_fixed fun _ => by simpa using moved_span (J := J) ∅

variable [Fintype ι] {A B : L.Sub ι} {e : ι ↪ J}

variable (S) in
@[simps] def heightOn : Height (Submodule Tame (J →₀ Tame)) :=
  ⟨fun X => X.FG ∧ Lies S X, hgt, ⟨fg_bot, lies_bot⟩, fun h k => ⟨h.1.sup k.1, lies_sup h.2 k.2⟩, fun h k => ⟨fg_inf h.1 k.1, lies_inf h.2 k.2⟩,
    fun _ => height_submodule_nonneg _, fun h k => height.submodular h.1 k.1⟩

end Arakelov.Lattice
