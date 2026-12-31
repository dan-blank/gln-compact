import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Filter
variable {p : ℕ} {B S M N : Type} [Group B] [TopologicalSpace B] [TopologicalSpace S] [MulAction B S] [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ B M} {τ : Representation ℤ B N}
  [IsTopologicalGroup B] [ContinuousSMul B S] [CompactSpace S]
variable (S M) in
def cs : Submodule ℤ (LocallyConstant S M) := LinearMap.range (LocallyConstant.constₗ ℤ)
variable (S ρ) in
def dq : Representation ℤ B (LocallyConstant S M ⧸ cs S M) := (fn S ρ).quotient _ (by rintro g _ ⟨m, rfl⟩; exact ⟨ρ g m, rfl⟩)
omit [CompactSpace S] in
theorem mkQ_eq_iff_exists_add_const {f g : LocallyConstant S M} : (cs S M).mkQ f = (cs S M).mkQ g ↔ ∃ m, ∀ s, f s = g s + m :=
  (Submodule.Quotient.eq _).trans (exists_congr fun m => LocallyConstant.ext_iff.trans (forall_congr' fun s => (eq_sub_iff_add_eq' (a := m) (b := f s) (c := g s)).trans eq_comm))
def cu {X : Type} [TopologicalSpace X] {z : X → S → M} (l : IsLocallyConstant z.uncurry) (x : X) : LocallyConstant S M := ⟨z x, l.comp_continuous (continuous_const.prodMk continuous_id)⟩
omit [AddCommGroup M] in
theorem isLocallyConstant_curry₃ {X : Type} [TopologicalSpace X] {z : X → S → M} (l : IsLocallyConstant z.uncurry) : IsLocallyConstant (cu l) := .desc _ (⇑) (isLocallyConstant_of_uncurry l) DFunLike.coe_injective
variable [CompactSpace B] [T2Space S] [TotallyDisconnectedSpace S]
end ProPGrothendieck.SO.V
