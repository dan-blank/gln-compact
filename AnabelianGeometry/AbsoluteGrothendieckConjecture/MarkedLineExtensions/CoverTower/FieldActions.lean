import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.CoordinateField

namespace AbsoluteGrothendieck.LocalLinesDensityOne.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {ι : Kb k →+* Qb p}
  {X : Ctx p} {A : Arith X} {q : Uab pr M →* X.F} {s : A.G1 →* E} {cb : Fin X.n → Fin (m + 3)} {tb : Fin X.n → E}
  {Mf : Type} [Field Mf] [Algebra (RatFunc (Qb p)) Mf] [FiniteDimensional (RatFunc (Qb p)) Mf] [Algebra (Qb p) Mf]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) Mf] {π1 : GaM Mf →* X.F} {κ' : Gam pr p ι →* MulAut X.F}
  {ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1)} {a1 : X.F →* RingAut (KernelFixedField₃ π1)} {κ : E →* MulAut X.F}
  {b : Fin X.n → Place (Qb p) Mf} {S : Finset (Place (Qb p) Mf)} {ε1 : ℕ → Qb p} {g : ℕ} {a : A.G1 →* RingAut Mf}

def sG (hC : Cov pr x p ι M q A.ρ1 s X.x cb tb) : A.G1 →* Gam pr p ι where
  toFun τ := ⟨(s τ, (τ : padicAbsGaloisGroup p)), hC.so τ⟩
  map_one' := Subtype.ext (Prod.ext (map_one s) rfl)
  map_mul' a b := Subtype.ext (Prod.ext (map_mul s a b) rfl)

def rt (ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1)) (hC : Cov pr x p ι M q A.ρ1 s X.x cb tb) (t : Mf) :
    A.G1 →* RingAut (CoverFieldWithCoordinate π1 t) := ac.comp (sG hC)

variable (t : Mf) [Fact (Transcendental (Qb p) t)] {y : Fin (m + 2) → ℚ_[p]}

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
