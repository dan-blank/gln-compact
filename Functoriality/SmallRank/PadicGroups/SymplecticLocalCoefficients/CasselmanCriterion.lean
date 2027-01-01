import Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.WhittakerFunctional
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Functoriality.SmallRank.PadicGroups.Decompositions.GindikinKarpelevichPositivity
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.WhittakerCompatibility
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Symplectic
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SurjectivitySpectrum
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WeakCasselmanCriterion
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν x κ : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {z : ℂ} (w : ι → ι → ℝ)
abbrev SmallNoncentralCocharacter : Type := {e : ι → ℤ // e ∈ D.Λ ∧ ¬ D.Cen e ∧ e ∈ Set.Icc (fun _ => -1) fun _ => 1}
instance : Fintype (SmallNoncentralCocharacter D) := @Fintype.ofFinite _ ((Set.finite_Icc _ _).subset fun _ h => h.2.2).to_subtype
variable [MeasurableSpace G] [BorelSpace G]
end LocalHarmonicAnalysis.WeakCasselmanCriterion
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
def eG (m n : ℕ) (i : Fin m) : SymplecticIndex₂ (m + n) := .inl (i.castAdd n)
def eS (m n : ℕ) : SymplecticIndex₂ n → SymplecticIndex₂ (m + n) := Sum.map (Fin.natAdd m) (Fin.natAdd m)
theorem lev_lamQ_one_eG : G4.Lev (maximalParabolicCocharacter m n) 1 (eG m n) := ⟨fun a b e => by simpa [eG] using e, fun a => by
  rcases a with a | a <;> induction a using Fin.addCases <;> simp [wtL, maximalParabolicCocharacter, eG, Fin.ext_iff]
  omega⟩
theorem lev_lamQ_zero_eS : G4.Lev (maximalParabolicCocharacter m n) 0 (eS m n) := ⟨Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩,
  fun a => by
  rcases a with a | a <;> induction a using Fin.addCases <;> simp [wtL, maximalParabolicCocharacter, eS, Fin.ext_iff] <;> omega⟩
abbrev SymplecticParabolicOfBlocks (v : Pl F) (m n : ℕ) := parabolicSp v (maximalParabolicCocharacter m n)
def pa : SymplecticParabolicOfBlocks v m n →* GLv (Fin m) v := MonoidHom.mk' (fun p => ⟨p.1.val.submatrix (eG m n) (eG m n),
  (p.1⁻¹).val.submatrix (eG m n) (eG m n), lev_lamQ_one_eG.inv p.2, mul_eq_one_comm.1 (lev_lamQ_one_eG.inv p.2)⟩)
  fun p q => Units.ext (lev_lamQ_one_eG.mul p.2 q.2)
def ph : SymplecticParabolicOfBlocks v m n →* Sp n (Fv F v) := MonoidHom.mk' (fun p => ⟨p.1.val.submatrix (eS m n) (eS m n),
  SymplecticGroup.mem_iff.2 (by
    have h := lev_lamQ_zero_eS.inv p.2
    rw [show (p.1⁻¹).val.submatrix (eS m n) (eS m n) =
        -(J _ _ * (p.1.val.submatrix (eS m n) (eS m n))ᵀ * J _ _) from Matrix.ext fun a b => by
      rw [submatrix_apply, symplectic_inv_apply]
      rcases a with a | a <;> rcases b with b | b <;> simp [eS, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]] at h
    simpa [Matrix.mul_assoc, J_squared] using congrArg (· * J (Fin n) (Fv F v)) h)⟩)
  fun p q => Subtype.ext (lev_lamQ_zero_eS.mul p.2 q.2)
variable {a a' : GLv (Fin m) v} {h h' : Sp n (Fv F v)} {l l' : Sp (m + n) (Fv F v)}
variable (n) in
def iG (a : GLv (Fin m) v) : Sp (m + n) (Fv F v) := mS (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_add_right m n) a)
variable (m) in
def iS (h : Sp n (Fv F v)) : Sp (m + n) (Fv F v) := AutomorphicRepresentationsGL.Sp.symplecticBlockEmbedding (Fin.natAddOrderEmb m) h
def lv (a : GLv (Fin m) v) (h : Sp n (Fv F v)) : Sp (m + n) (Fv F v) := iG n a * iS m h
instance : (dN v m n).IsHaarMeasure := (explicit_unipotentHaarMeasure_holds F v m n).1
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
variable {ψ : AddChar (Fv F v) Circle} {σ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
  {f : Sp (m + n) (Fv F v) → ℂ} {l w : Sp (m + n) (Fv F v)} {z : ℂ}
def GG (z : ℂ) (f : Sp (m + n) (Fv F v) → ℂ) (g : Sp (m + n) (Fv F v)) (u : MaximalParabolicRadical₂ v m n) (a : GLv (Fin m) v)
    (h : Sp n (Fv F v)) : ℂ := ((‖a.val.det‖ : ℂ) ^ z)⁻¹ * f (lv a h * ((w0 v m n)⁻¹ * u.1 * g))
end LocalCoefficients.SymplecticLocalCoefficient
end
end
