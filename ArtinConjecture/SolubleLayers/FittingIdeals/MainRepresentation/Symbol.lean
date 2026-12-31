import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.PresentedModule
import ArtinConjecture.SolubleLayers.FittingIdeals.Representability.FlatComplexes

namespace ArtinSoluble.R.Main

open TensorProduct LinearMap

variable {A G ι Ω W : Type} [CommRing A] [Group G] [Preorder ι] [MulAction G Ω] [AddCommGroup W] [Module A W]
  {S X Y : Cplx A G ι}

structure Values (loc : X.Hom Y) (Z : Set Ω) (π : Representation A G W) where
  r : ∀ L, Y.C0.obj L → Ω → W
  sub : ∀ {L y y'}, Y.d0.app L y = 0 → Y.d0.app L y' = 0 → ∀ v ∈ Z, r L (y - y') v = r L y v - r L y' v
  res : ∀ {L L' y} (h : L ≤ L'), Y.d0.app L y = 0 → ∀ v ∈ Z, r L' (Y.C0.res h y) v = r L y v
  equiv : ∀ {L y} g, Y.d0.app L y = 0 → ∀ v ∈ Z, r L (Y.C0.ρ L g y) (g • v) = π g (r L y v)
  const : ∀ {L x}, X.d0.app L x = 0 → ∀ v ∈ Z, ∀ v' ∈ Z, r L (loc.f0.app L x) v = r L (loc.f0.app L x) v'

namespace Values

variable {loc : X.Hom Y} {Z : Set Ω} {π : Representation A G W} (R : Values loc Z π) (inc : S.Hom X)

def Rel {L : ι} (L' : ι) (z : S.C1.obj L) (t : Ω → W) : Prop :=
  ∃ (h : L ≤ L') (a : _), X.d0.app L' a = inc.f1.app L' (S.C1.res h z) ∧ ∀ v ∈ Z, t v = R.r L' (loc.f0.app L' a) v

variable {R inc} (e0 : Sys.Exact inc.f0 loc.f0) (e1 : Sys.Exact inc.f1 loc.f1) {L L' L'' : ι} {z z' : S.C1.obj L}
  {t t' : Ω → W}
include e1

theorem d0_loc {a} (h : X.d0.app L a = inc.f1.app L z) : Y.d0.app L (loc.f0.app L a) = 0 := by
  rw [loc.comm0, h, (e1.exact L).apply_apply_eq_zero]

theorem Rel.mono (h : R.Rel inc L' z t) (l : L' ≤ L'') : R.Rel inc L'' z t := by
  obtain ⟨k, a, ha, ht⟩ := h
  refine ⟨k.trans l, X.C0.res l a, by rw [X.d0.app_res, ha, ← inc.f1.app_res, S.C1.res_res], fun v hv => ?_⟩
  rw [loc.f0.app_res, R.res l (d0_loc e1 ha) v hv, ht v hv]

theorem Rel.act (hZ : ∀ g : G, ∀ v ∈ Z, g • v ∈ Z) (h : R.Rel inc L' z t) (g : G) :
    R.Rel inc L' (S.C1.ρ L g z) fun v => π g (t (g⁻¹ • v)) := by
  obtain ⟨k, a, ha, ht⟩ := h
  refine ⟨k, X.C0.ρ L' g a, by rw [X.d0.app_ρ, ha, ← inc.f1.app_ρ, S.C1.res_ρ], fun v hv => ?_⟩
  beta_reduce
  rw [ht _ (hZ _ v hv), ← R.equiv g (d0_loc e1 ha) _ (hZ _ v hv), smul_inv_smul, loc.f0.app_ρ]

include e0

theorem Rel.unique [IsDirectedOrder ι] (h : R.Rel inc L' z t) (h' : R.Rel inc L'' z' t') {s}
    (e : z = z' + S.d0.app L s) {v v'} (hv : v ∈ Z) (hv' : v' ∈ Z) : t v - t v' = t' v - t' v' := by
  obtain ⟨N, l, l'⟩ := exists_ge_ge L' L''
  obtain ⟨k, a, ha, ht⟩ := h.mono e1 l
  obtain ⟨_, a', ha', ht'⟩ := h'.mono e1 l'
  have := R.const (x := a - a' - inc.f0.app N (S.C0.res k s)) (by
    rw [map_sub, map_sub, ha, ha', inc.comm0, S.d0.app_res, e, map_add, map_add]; abel) v hv v' hv'
  rw [map_sub, (e0.exact N).apply_apply_eq_zero, sub_zero, map_sub, R.sub (d0_loc e1 ha) (d0_loc e1 ha') v hv,
    R.sub (d0_loc e1 ha) (d0_loc e1 ha') v' hv'] at this
  rwa [ht v hv, ht v' hv', ht' v hv, ht' v' hv', sub_eq_sub_iff_sub_eq_sub]

end Values

theorem exact_tensor {M N P : Sys A G ι} {f : M.Hom N} {g : N.Hom P} (e : Sys.Exact f g)
    (hP : ∀ L, Module.Flat A (P.obj L)) (E : Type) [AddCommGroup E] [Module A E] :
    Sys.Exact (f.tensor E) (g.tensor E) where
  inj L := (lTensor_inj_iff_rTensor_inj E _).1
    (LinearMap.lTensor_injective_of_exact_of_flat (g.app L) (e.surj L) (f.app L) (e.inj L) (e.exact L) E)
  exact L := rTensor_exact E (e.exact L) (e.surj L)
  surj L := rTensor_surjective E (e.surj L)

end ArtinSoluble.R.Main
