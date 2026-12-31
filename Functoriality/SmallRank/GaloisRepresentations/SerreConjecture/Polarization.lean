import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMTypesWeights
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FrobeniusData
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.BiquadraticRestriction
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.CrystallineWeights
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.H.n
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphyLifting.E.HalfExponentFrobenius (half_id half_ne)
open AutomorphyLifting (IsDefiniteUnitaryBaseField IsPolarisedLift)
open AutomorphyLifting.E (Rg IsPlaceCMType InfinityTypeMatchesHodgeTate htx)
open AutomorphyLifting.LiftingInductionStage (stage)
open AutomorphyLifting.E.CMTypeTargetWeight (exists_isPlaceCMType_of_split isPlaceCMType_of_le targetWeight targetWeight_admissible infinityTypeMatchesHodgeTate_of_wt_wtg)
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice
variable {l n : ℕ} [Fact l.Prime]

theorem core (hW : AutomorphyLifting.E.JacobiSumWeightsMetabelianRigidity) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF) (hT : AutomorphyLifting.T.Tow) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up)
    (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) {K N₀ : Fld} [NumberField K]
    (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin 2)) (r : Rep 2 (Ol l)) (B' : Finset ℕ) (fN₀ : FiniteDimensional ℚ N₀)
    (fK : Fd K) (cπ : IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (att : IsAttachedHalfExponent π ι (hf 2) r) (lf : IsPolarisedLift K r r) :
    ∃ (K₃ : Fld) (_ : NumberField K₃) (Φ : Set (Ideal Zb)) (π₄ : Cusp K₃ (Fin 2)) (r₃ : Rep 2 (Ol l)), K ≤ K₃ ∧
      IsDefiniteUnitaryBaseField l 4 K₃ ∧ IsPlaceCMType l K₃ Φ ∧ IsUnitaryConjSelfDual π₄ ∧ InfinityTypeMatchesHodgeTate ι π₄ (htx l Φ 2 2 0) ∧ (∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P) ∧
      IsAttachedHalfExponent π₄ ι (hf 2) r₃ ∧ AutomorphyLiftingStatement.Iso (Gal K₃) (red r) (red r₃) ∧ Big K₃ (red r) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B' P → loc K₃ P ≤ Gal N₀ := by
  have lp : l.Prime := Fact.out
  have n0 : 0 < 2 := by norm_num
  have uπ : π.Unitary := cπ.1
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨K₁, t1, bf1, big1⟩ := stage 4 hB hIm fK lf.rep lf.big
  obtain ⟨B₀, hB₀⟩ := (hLo 2 K π ⊥ n0 fK uπ).2.2.1
  obtain ⟨N₁, f1, hN₁⟩ := hIw 2 K π n0 fK uπ
  have fN : FiniteDimensional ℚ ((N₁ ⊔ cyc (l ^ 2) : Fld) ⊔ N₀ : Fld) :=
    fd_sup (fd_sup f1 (fd_cyc (pow_pos lp.pos 2))) fN₀
  generalize hN : ((N₁ ⊔ cyc (l ^ 2) : Fld) ⊔ N₀ : Fld) = N at fN
  have XN : (N₁ ⊔ cyc (l ^ 2) : Fld) ≤ N := hN ▸ le_sup_left
  have N0N : N₀ ≤ N := hN ▸ le_sup_right
  generalize hBdef : insert l (B₀ ∪ B') = B
  have lB : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P h o => o l (by simp [← hBdef]) lp h
  have oB : ∀ {P : Ideal Zb}, Off B P → Off B₀ P ∧ Off B' P := fun o => off_of (hBdef ▸ o)
  obtain ⟨K₂, t2, f2, tb, -, bg2, -⟩ := hT l 2 K₁ N r B ∅ bf1.fd
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t1))) fN (Finset.disjoint_empty_right _)
  have big2 := bg2 big1
  have t12 : FieldTower₃ K K₂ := t1.trans t2
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : FiniteDimensional ℚ N := fN
  have : NumberField K₂ := { to_charZero := inferInstance, to_finiteDimensional := f2.1.fd }
  have irr2 : Irr (Gal K₂) (red r) := Irr.mono big2.1 inf_le_left
  have A₁ := (hAt l 2 K ι π (hf 2) r).2 n0 uπ att
  obtain ⟨π₂, u2, bc2⟩ := A₁.2.2.2.2.2.2 K₂ t12 (TensorProductLifting.irr_gen irr2)
  have att2 : IsAttachedHalfExponent π₂ ι (hf 2) r := (A₁.1 K₂ π₂ (le_of_fieldTower₃ t12)).1 bc2
  have up2 := hUp 2 K K₂ π π₂ fK t12 uπ u2 bc2
  have sph2 : ∀ P : Ideal Zb, Off B P → P.IsMaximal → Sph π₂ P := fun P o m =>
    (up2.2.2.2.2.2.2 P).2.1 (hB₀ P m (oB o).1)
  have rg : Rg π₂ := ⟨by norm_num, f2, up2.2.1 cπ, regularAlgebraic_baseChange_of_tower hUp fK t12 uπ u2 bc2 ra, fun P m => by
    by_cases o : Off B P
    · exact .inr (sph2 P o m)
    · exact .inl (tb P m o).1⟩
  have bf2 : IsDefiniteUnitaryBaseField l 4 K₂ := (hB l 4 K₁ lp).1 K₂ bf1 t2
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P}
  have dv : IsSplitPlaceSetAwayFromEll l K₂ U := ⟨fun _ h => h.1, fun P h => (tb P h.1 h.2.1).1, fun P h => h.2.2,
    ⟨B, fun P h => h.2.1⟩, fun P h g _ => ⟨max_smul h.1 g, by rw [off_smul]; exact h.2.1,
      by rw [nat_smul_mem]; exact h.2.2⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_isPlaceCMType_of_split (l := l) hFl f2 fun P m h => (bf2.ell P m h).1
  obtain ⟨π₃, r₃, c3, w3, at3, iso3, loc3⟩ := hW l 2 K₂ ι π₂ r U (targetWeight Φ ι 2 2) rg
    ((hB l 4 K₂ lp).2.1 2 (by norm_num) bf2)
    (targetWeight_admissible f2 hΦ (by norm_num)) att2 irr2 dv
    (fun P h => ⟨hN₁ K₂ π₂ t12 u2 bc2 P h.1 (((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_left.trans XN))),
      ((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_right.trans XN))⟩)
    (fun P m h => by
      have := m
      exact WeilDeligneTheory.one_lt_residueCard₁₃ K₂ P)
    (fun P m hU h => sph2 P (by
      by_contra o
      exact hU ⟨m, o, h⟩) m)
  have sm : ∀ P : Ideal Zb, Off B P → (l : Zb) ∉ P := fun P o h => lB P h o
  obtain ⟨N₃, f3, -, hk⟩ := hK 2 K₂ π₃ {P | P.IsMaximal ∧ ¬ Off B P} B f2 c3.1 fun P h => h.2
  obtain ⟨K₃, t3, f3', tb3, -, bg3, -⟩ := hT l 2 K₂ N₃ r B ∅ f2
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t12))) f3 (Finset.disjoint_empty_right _)
  have big3 := bg3 big2
  have t13 : FieldTower₃ K K₃ := t12.trans t3
  have : FiniteDimensional ℚ K₃ := f3'.1.fd
  have nK₃ : NumberField K₃ := { to_charZero := inferInstance, to_finiteDimensional := f3'.1.fd }
  have le23 : K₂ ≤ K₃ := le_of_fieldTower₃ t3
  have le13 : K ≤ K₃ := le_of_fieldTower₃ t13
  have isoR : AutomorphyLiftingStatement.Iso (Gal K₃) (red r) (red r₃) := (iso3.mono (Gal_anti le23)).symm
  have A₃ := (hAt l 2 K₂ ι π₃ (hf 2) r₃).2 n0 c3.1 at3
  obtain ⟨π₄, u4, bc4⟩ := A₃.2.2.2.2.2.2 K₃ t3 (TensorProductLifting.irr_gen ((Irr.mono big3.1 inf_le_left).iso isoR))
  have at4 : IsAttachedHalfExponent π₄ ι (hf 2) r₃ := (A₃.1 K₃ π₄ le23).1 bc4
  have up4 := hUp 2 K₂ K₃ π₃ π₄ f2 t3 c3.1 u4 bc4
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P m => by
    by_cases o : Off B P
    · exact (up4.2.2.2.2.2.2 P).2.1 ((loc3 P m).2 (fun h => h.2.1 o) (sm P o))
    · refine (hk K₃ π₄ t3 u4 bc4 P ⟨m, o⟩ (tb3 P m o).2).1 ((loc3 P m).1 ?_)
      by_cases h : (l : Zb) ∈ P
      · exact .inr h
      · exact .inl ⟨m, o, h⟩
  have bf3 : IsDefiniteUnitaryBaseField l 4 K₃ := (hB l 4 K₂ lp).1 K₃ bf2 t3
  have inf3 : InfinityTypeMatchesHodgeTate ι π₃ (htx l Φ 2 2 0) := infinityTypeMatchesHodgeTate_of_wt_wtg hΦ w3
  refine ⟨K₃, nK₃, Φ, π₄, r₃, le13, bf3, isPlaceCMType_of_le f2 f3' le23 hΦ, up4.2.1 c3,
    fun ψ => (up4.2.2.1 ψ).trans (inf3 ψ), sph4, at4, isoR, big3, fun P m o => ?_⟩
  have oB' : ¬ Off B P := fun z => o (oB z).2
  exact (loc_mono le23).trans (((tb P m oB').2).trans (Gal_anti N0N))
end TotallyRealModularity.H.n
end
end
