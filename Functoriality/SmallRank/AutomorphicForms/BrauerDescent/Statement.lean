import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Functoriality.SmallRank.RepresentationTheory.BrauerInduction.NilpotentSubgroups
import Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation

structure AutOver (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (D : Set (Ideal Zb)) (π : Cusp K (Fin n)) : Prop where
  rg : Rg π
  w0 : W0 π
  att : IsAttachedIntegerExponent π ι (hf n) r
  sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P
  su : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P r → Sph π P

def UnramifiedAtNonsplitPlaces (K : Fld) (l : ℕ) [Fact l.Prime] {n : ℕ} (r : Rep n (Ol l)) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ ((l : Zb) ∉ P ∧ Unram K P r)

def RamSpl (K Lp : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal (kp K) ≤ Gal Lp

def DescentFromBiquadraticCM : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (B₀ : Finset (AutomorphicTensorProduct.Pl F)),
  Odd n → 1 < n → IsRep (Gal F) r → Pol (kp F) F (eps l) (gen r) → (∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P) →
  (∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n),
    IsSplitPlaceSetAwayFromEll l Q.k D ∧ Two D ∅ ∧ Irr (Gal Q.k) (gen r) ∧ UnramifiedAtNonsplitPlaces Q.k l r ∧ AutOver l n Q.k ι r D π) →
  ∃ π : Cusp F (Fin n), W0 π ∧ IsAttachedIntegerExponent π ι (hf n) r

end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
namespace BrauerDescentCMFields
open PolarisedDeformation

theorem maximalRealSubfield_mono₂ {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := inf_le_inf_right _ h

theorem conj_ex : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, φ, hc⟩

theorem conj_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  mem_Gal.2 fun _ hx => (IntermediateField.mem_fixedField_iff _ _).1
    (IntermediateField.mem_inf.1 hx).2 c (Subgroup.subset_closure hc)

theorem cm_key {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) : Gal (kp K) ⊓ Gal L ≤ Gal K := by
  intro g hg
  obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
  by_contra gn
  obtain ⟨c, hc⟩ := conj_ex
  have := hK.1.two g g1 c (conj_mem hc) gn (hK.1.cx c hc)
  have m := Gal_anti h this
  exact hL.1.cx c hc (by simpa using mul_mem (inv_mem g2) m)

theorem loc_anti {K K' : Fld} (h : K ≤ K') (P : Ideal Zb) : loc K' P ≤ loc K P :=
  inf_le_inf_left _ (Gal_anti h)

theorem spl_mono {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) {P : Ideal Zb} (hs : Spl L P) :
    Spl K P := by
  intro g hg
  exact cm_key hL hK h ⟨hg.2, hs (loc_anti (maximalRealSubfield_mono₂ h) P hg)⟩

theorem pol_mono {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) {n : ℕ} {A : Type} [CommRing A]
    {e : G → A} {r : Rep n A} (hp : Pol (kp L) L e r) : Pol (kp K) K e r := by
  intro s hs sn g hg
  exact hp s (Gal_anti (maximalRealSubfield_mono₂ h) hs) (fun m => sn (cm_key hL hK h ⟨hs, m⟩)) g (Gal_anti h hg)

theorem isRep_mono {l m : ℕ} [Fact l.Prime] {H H' : Subgroup G} (h : H' ≤ H) {ρ : Rep m (Ol l)}
    (hr : IsRep H ρ) : IsRep H' ρ :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono fun _ hx => h hx⟩

theorem unram_mono {A : Type} [CommRing A] {m : ℕ} {K K' : Fld} (h : K ≤ K') {P : Ideal Zb}
    {r : Rep m A} (hu : Unram K P r) : Unram K' P r :=
  fun g hg => hu g ⟨hg.1, Gal_anti h hg.2⟩

theorem le_of_tower₁₃ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => exact ih.trans s.choose_spec.2.2.2.1

theorem divisionPlaces_mono {l : ℕ} {L K : Fld} {D : Set (Ideal Zb)} (hL : Fd L) (hK : Fd K) (h : L ≤ K)
    (d : IsSplitPlaceSetAwayFromEll l L D) : IsSplitPlaceSetAwayFromEll l K D :=
  ⟨d.max, fun P hP => spl_mono hL hK h (d.spl P hP), d.ne, d.fin,
    fun P hP g hg => d.inv P hP g (Gal_anti (maximalRealSubfield_mono₂ h) hg)⟩

end BrauerDescentCMFields

end DworkFamily
end
end
section

open NumberField Filter
open scoped Classical

noncomputable section
namespace DworkFamily
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

def InducedInfinitesimalChar : Prop := ∀ (L E : Fld) [NumberField L] [NumberField E] [IsCMField L] [IsCMField E] (h : L ≤ E)
  (A : Isob L) (B : Isob E), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → IsWeakAutomorphicInduction h B A → ∀ φ : L →+* ℂ,
  isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : E →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ'

end DworkFamily
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace DworkFamily.BrauerDescentLocalParameters
open AutomorphicRepresentationsGL CharactersWithLocalConditions
def SameRefl : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), RankinSelbergTheory.SameInf π π
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end DworkFamily.BrauerDescentLocalParameters
section
open Complex
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open DirichletSeriesPositivity
def yv (x : ℤ × ℂ) : ℂ := x.2 + (x.1.natAbs : ℂ) / 2
def gR (X : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (X.map fun x => RankinSelbergTheory.iC x.1 (s + x.2) / RankinSelbergTheory.iC x.1 (1 - s - x.2)).prod
def P (X : Multiset (ℤ × ℂ)) (t : ℂ) : ℤ := (X.map fun x => pole (t + yv x)).sum
end DworkFamily.BrauerDescentLocalParameters
end
section
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL
variable {ι : Type} [Fintype ι]
def sh (a : ι → ℤ) (X : ι → Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) :=
  ∑ i, (X i).map fun x => (x.1 + 2 * a i, x.2)
end DworkFamily.BrauerDescentLocalParameters
end
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
section
open NumberField Filter Polynomial
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem localComponentClass_hecke_cusp (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : localComponentClass χ.cusp v = ch (lch χ v) :=
  (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso ((LocalHarmonicAnalysis.locAll.1 k 1 χ.cusp v).2.2.1 _ (χ.isLoc v))).symm
end DworkFamily.BrauerDescentLocalParameters
end
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
variable [IsTotallyComplex k] (h : k ≤ k')
def φb (w' : CP k') : k →+* ℂ := w'.1.embedding.comp (incl h)
def Pos (w' : CP k') : Prop := φb h w' = (InfinitePlace.mk (φb h w')).embedding
end DworkFamily.BrauerDescentLocalParameters
end
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
open NumberField.ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem inf_ind (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField k] (h : k ≤ k')
    {A' : Isob k'} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (hW : IsWeakAutomorphicInduction h A' A) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter A' φ' := by
  intros; apply _root_.BaseChangeAndInduction.Ar.inf_ind <;> assumption
end DworkFamily.BrauerDescentLocalParameters
end
namespace DworkFamily
open BaseChangeAndInduction
theorem inducedInfinitesimalChar_of_functionalEquation (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : BrauerDescentLocalParameters.SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) : InducedInfinitesimalChar :=
  fun _ _ _ _ _ _ h _ _ uA uB hW φ => BrauerDescentLocalParameters.inf_ind LG gl FE ss G MS h uB uA hW φ
end DworkFamily
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DworkFamily.BrauerDescentConjugateFields
open PolarisedDeformation

lemma conj_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 hx).2 c
    (Subgroup.subset_closure hc)

lemma tr_of {k : Fld} (hk : FiniteDimensional ℚ k) (h : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal k) : TR k := by
  refine ⟨hk, ⟨fun w => ?_⟩⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb w.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hck := h c ⟨φ, hc⟩
  ext a
  simp only [ComplexEmbedding.conjugate_coe_eq, Function.comp_apply]
  rw [← hφ, ← hc, mem_Gal.1 hck a a.2]

lemma fd_le {K K' : Fld} (h : K ≤ K') [FiniteDimensional ℚ K'] : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

lemma totallyReal_maximalRealSubfield (K : Fld) [FiniteDimensional ℚ K] : TR (kp K) :=
  tr_of (fd_le (inf_le_left : kp K ≤ K)) fun _ hc => conj_mem hc

lemma le_of_Gal {k k' : Fld} (h : Gal k' ≤ Gal k) : k ≤ k' := by
  have e : IntermediateField.fixedField (Gal k') = k' :=
    InfiniteGalois.fixedField_fixingSubgroup k'
  intro x hx
  rw [← e]
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => mem_Gal.1 (h hf) x hx

end DworkFamily.BrauerDescentConjugateFields
end
end
