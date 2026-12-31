import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Functoriality.SmallRank.RealGroups.LanglandsClassification.BadulescuRenardStatement
import Functoriality.SmallRank.PadicGroups.UnitaryGeneric.RankinSelbergHolomorphy
section
open NumberField Matrix Filter Topology
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BadulescuRenardClassification
namespace ShintaniLocalBaseChange
section loc
variable (x y : Pt) (f : x.K →+* y.K) (τ : y.K ≃+* y.K) {n : ℕ}
def Cyc : Prop := x.IsLocalExtension y ∧ x.IsExt y f ∧ ∀ b, τ b = b ↔ b ∈ f.range
variable {y}
end loc
section arch
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def Comp {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (V : Submodule ℂ (H → ℂ))
    (M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop := IsIrreducibleAdmissibleLieKModule M ∧ Maps j M V
end arch
structure IC (K : Type) [Field K] [NumberField K] (n : ℕ) where
  β : SymplecticTransfer.Blocks n
  m : Fin β.r → ℕ
  o : ∀ i, Fin (m i) ≃o β.B i
  c : ∀ i, Cusp K (Fin (m i))
  un : ∀ i, (c i).Unitary
namespace IC
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (Q : IC K n)
def loc (v : AdelicSymplecticBasics.Pl K) : Rp (GLv (Fin n) v) :=
  parabolicProduct Q.β fun i => reidx (Q.o i).symm.toEquiv ((Q.c i).loc v)
def IsRealPlaceComponent (w : RP K) (X : Submodule ℂ (GL (Fin n) ℝ → ℂ)) : Prop :=
  ∃ M : ∀ i, Submodule ℂ (GL (Fin (Q.m i)) ℝ → ℂ), (∀ i, Comp (jR w) (Q.c i).1 (M i)) ∧
    X = ind Q.β (fun i => ⟨Q.m i, M i⟩) Q.o
def IsComplexPlaceComponent (w : CP K) (X : Submodule ℂ (GL (Fin n) ℂ → ℂ)) : Prop :=
  ∃ M : ∀ i, Submodule ℂ (GL (Fin (Q.m i)) ℂ → ℂ), (∀ i, Comp (jC w) (Q.c i).1 (M i)) ∧
    X = ind Q.β (fun i => ⟨Q.m i, M i⟩) Q.o
end IC
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
end ShintaniLocalBaseChange
open ShintaniLocalBaseChange
def U4 (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (d : Fin β.r → Md 𝕜)
  (o : ∀ i, Fin (d i).1 ≃o β.B i) (D : ∀ i, SD 𝕜 (d i).1) (E : SD 𝕜 n) L, β.r = 2 →
  (∀ i, IsIrreducibleAdmissibleLieKModule (d i).2 ∧ Maps (MonoidHom.id _) (D i).lam (d i).2) →
  (∃ e : Fin E.β.r ≃ Σ i, Fin (D i).β.r, ∀ j, Eqv (E.d j) ((D (e j).1).d (e j).2)) →
  IsIrreducibleAdmissibleLieKModule L → Maps (MonoidHom.id _) E.lam L → ∃ Q ≤ ind β d o, IsGK Q ∧ Maps (MonoidHom.id _) Q L
end AutomorphicRepresentationsGL
end
end
section
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL
def BoundTowardsRamanujanArchimedean : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  (∀ w φ, HasRealParameter (jR w) π.1 φ → ∀ a ∈ φ, |a.2| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) ∧
  ∀ w φ, HasComplexParameter (jC w) π.1 φ → ∀ a ∈ φ, |a.2.re| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)
namespace ArchimedeanBaseChange
def InducingCharacterParityCount (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (z : ℂ) : ℕ := (φ.map fun a => match a.1 with
  | .inl c => if ∃ m : ℤ, a.2 + c.2 * Complex.I + (c.1.toNat : ℕ) = z + 2 * m then 1 else 0
  | .inr c => if ∃ m : ℤ, a.2 + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2 = z + m then 1 else 0).sum
end ArchimedeanBaseChange
end AutomorphicRepresentationsGL
end
end
section
noncomputable section
namespace AutomorphicRepresentationsGL
open BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def ShintaniLocalBaseChange.IsUnitaryGKModule (M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop := ∃ B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ, LocalHarmonicAnalysis.GelfandKazhdan.IsPositiveSemidefiniteForm B ∧
  (∀ f, B f f = 0 → f = 0) ∧ ∀ f g f' g' : M,
    (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), f'.1 = SymplecticTransfer.rt k f.1 → g'.1 = SymplecticTransfer.rt k g.1 → B f' g' = B f g) ∧
    ∀ X, f'.1 = lieDerivativeAlong (MonoidHom.id _) X f.1 → g'.1 = lieDerivativeAlong (MonoidHom.id _) X g.1 → B f' g + B f g' = 0
def U0 (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (d : Fin β.r → Md 𝕜)
  (o : ∀ i, Fin (d i).1 ≃o β.B i), β.r = 2 → (∀ i, IsIrreducibleAdmissibleLieKModule (d i).2 ∧ ShintaniLocalBaseChange.IsUnitaryGKModule (d i).2) →
  IsIrreducibleAdmissibleLieKModule (ind β d o) ∧ ShintaniLocalBaseChange.IsUnitaryGKModule (ind β d o)
end AutomorphicRepresentationsGL
end
end
