import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Main
import Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace AutomorphyLifting.CommutingMatrixReducibility
open PolarisedDeformation
variable {A : Type} [Field A] {n c : ℕ}

def E (τ : Equiv.Perm (Fin c)) (B : Fin c → Matrix (Fin n) (Fin n) A) : Matrix (Fin (n * c)) (Fin (n * c)) A :=
  fun x y => if (finProdFinEquiv.symm x).2 = τ (finProdFinEquiv.symm y).2 then
    B (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 else 0

end AutomorphyLifting.CommutingMatrixReducibility
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.CommutingMatrixReducibility
open PolarisedDeformation PolarisedDeformation.da
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

lemma one_of {B : Isob K} (h : B.card = 1) {N : ℕ} (r : AutomorphicTensorProduct.rank B = N) :
    ∃ (hN : 0 < N) (π : Cusp K (Fin N)), B = {cf π hN} := by
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 h
  obtain rfl : π.rk = N := by simpa [AutomorphicTensorProduct.rank] using r
  exact ⟨π.2, π.f, rfl⟩

end AutomorphyLifting.CommutingMatrixReducibility
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob IsWeakAutomorphicInduction)
open BaseChangeAndInduction (cjI isobaricInfinitesimalCharacter)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.CuspidalInductionTower
open PolarisedDeformation PolarisedDeformation.da

lemma inf_fix {k : Fld} [NumberField k] [IsTotallyComplex k] {A : Isob k} {σ : k ≃+* k} (f : cjI σ A = A) (ψ : k →+* ℂ) :
    isobaricInfinitesimalCharacter A (ψ.comp σ.toRingHom) = isobaricInfinitesimalCharacter A ψ := by
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, BaseChangeAndInduction.Ar.pE_comp_eq_of_cjI_eq LocalHarmonicAnalysis.locAll.2.1 A σ f ψ]

lemma inf_ne {k : Fld} [NumberField k] [IsTotallyComplex k] (b : AutomorphicTensorProduct.CF k) (ψ : k →+* ℂ) : isobaricInfinitesimalCharacter {b} ψ ≠ 0 := fun e => by
  have := congrArg Multiset.card e
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, AutomorphicRepresentationsGL.pz, Multiset.card_map, BaseChangeAndInduction.Ar.card_isobaricEmbeddingParam LocalHarmonicAnalysis.locAll.2.1] at this
  exact b.2.ne' (by simpa [AutomorphicTensorProduct.rank] using this)

lemma not_nodup {s : Multiset ℂ} (h : s ≠ 0) : ¬ (s + s).Nodup := fun n => by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 n).2.2 ha ha

theorem card_one (S : Sp) (D : BaseChangeAndInduction.Desc) {K K' : Fld} [NumberField K] [NumberField K'] (x : AutomorphicTensorProduct.CF K')
    (ux : AutomorphicTensorProduct.Unit {x}) (t : FieldTower₃ K K') (h : K ≤ K') (N : Nor K K')
    (H : ∀ φ : K →+* ℂ, (∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {x} φ').Nodup) :
    ∀ B : Isob K, AutomorphicTensorProduct.Unit B → IsWeakAutomorphicInduction h {x} B → Multiset.card B = 1 := by
  refine fieldTower_induction_bottom (Q := fun a _ h => Nor a K' →
    (∀ φ : a →+* ℂ, (∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {x} φ').Nodup) →
    ∀ B : Isob a, AutomorphicTensorProduct.Unit B → IsWeakAutomorphicInduction h {x} B → Multiset.card B = 1) (fun _ _ B uB w => ?_)
    (fun a a' _ _ _ _ d s σ η C h st u u' t ih N H B uB w => ?_) t h N H
  · rw [isWeakInduction_unique₂ S uB ux w (isWeakInduction_refl _)]; simp
  have hd := st.2.2.1
  obtain ⟨B', I⟩ := exists_isAI_of_tower S t h (N.mono C.le) {x} ux
  have sub : ∀ ψ : a' →+* ℂ, Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = ψ) ⊆
      Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl (C.le.trans h)) = ψ.comp (incl C.le)) := by
    intro ψ φ' m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m ⊢
    rw [← m]; rfl
  have c1 := ih (N.mono C.le) (fun ψ => Multiset.nodup_of_le
    (Finset.sum_le_sum_of_subset (sub ψ)) (H (ψ.comp (incl C.le)))) B' I.u I.ai
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 c1
  obtain ⟨B₂, u₂, ai₂, -⟩ := S.ai a a' d s σ η C hd u u' {b} I.u
  have eB : B = B₂ := isWeakInduction_unique₂ S uB u₂ w (isWeakInduction_trans₂ ai₂ I.ai)
  rw [eB]
  refine ((D a a' d s σ η C hd u u').2.1 b B₂ I.u u₂ ai₂).1 fun fix => ?_
  obtain ⟨ψ⟩ : Nonempty (a' →+* ℂ) := inferInstance
  have ne : ψ.comp σ.toRingHom ≠ ψ := fun e => by
    refine cyc_not C hd (mem_Gal.2 fun y hy => ?_)
    have : ψ (σ ⟨y, hy⟩) = ψ ⟨y, hy⟩ := DFunLike.congr_fun e _
    have := ψ.injective this
    exact (C.res ⟨y, hy⟩).symm.trans (congrArg Subtype.val this)
  have e1 : (ψ.comp σ.toRingHom).comp (incl C.le) = ψ.comp (incl C.le) := RingHom.ext fun y => by
    have : σ (incl C.le y) = incl C.le y := Subtype.ext ((C.res _).trans (mem_Gal.1 C.mem _ y.2))
    exact congrArg ψ this
  have E := inf_fix fix ψ
  have dj : Disjoint (Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = ψ))
      (Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = ψ.comp σ.toRingHom)) :=
    Finset.disjoint_filter.2 fun φ' _ p q => ne (q.symm.trans p)
  have su := Finset.union_subset (sub ψ) (e1 ▸ sub (ψ.comp σ.toRingHom))
  have nd := Multiset.nodup_of_le (Finset.sum_le_sum_of_subset su) (H (ψ.comp (incl C.le)))
  rw [Finset.sum_union dj, ← I.inf ψ, ← I.inf (ψ.comp σ.toRingHom), E] at nd
  exact not_nodup (inf_ne b ψ) nd

end AutomorphyLifting.CuspidalInductionTower
end
end
