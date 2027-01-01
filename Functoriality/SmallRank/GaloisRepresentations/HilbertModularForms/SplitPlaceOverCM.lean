import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace HilbertGaloisRepresentation.A
theorem split_map {α β : Type*} (f : α → β) (S T : Multiset β) : ∀ Z : Multiset α, S + T = Z.map f →
    ∃ Z₁ Z₂, Z = Z₁ + Z₂ ∧ S = Z₁.map f ∧ T = Z₂.map f := by
  induction S using Multiset.induction_on with
  | empty => exact fun Z h => ⟨0, Z, by simp, by simp, by simpa using h⟩
  | cons a S ih =>
    intro Z h
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 (h ▸ by simp : a ∈ Z.map f)
    obtain ⟨Z', rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.cons_add, Multiset.map_cons, Multiset.cons_inj_right] at h
    obtain ⟨Z₁, Z₂, rfl, rfl, rfl⟩ := ih Z' h
    exact ⟨z ::ₘ Z₁, Z₂, by simp, by simp, rfl⟩
/-- An isobaric sum whose support at `v` consists of unramified characters with close exponents is spherical at `v`. -/
theorem spherical_of_support (gl : Glob) {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) (A : Isob k) : ∀ Z : Multiset ℂ,
    isobaricSupport A v = Z.map (fun z => ch (nu (WeilDeligneTheory.ptV k v) z)) → (∀ z ∈ Z, ∀ z' ∈ Z, |(z - z').re| < 1) →
    SphI A v ∧ satI A v = Z.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  induction A using Multiset.induction_on with
  | empty =>
    intro Z h _
    have : Z = 0 := Multiset.map_eq_zero.1 (h.symm.trans (Multiset.zero_bind _))
    subst this
    exact ⟨fun π h => absurd h (Multiset.notMem_zero π), rfl⟩
  | cons π A ih =>
    intro Z h hb
    obtain ⟨Z₁, Z₂, rfl, h1, h2⟩ := split_map _ _ _ Z ((Multiset.cons_bind π A _).symm.trans h)
    obtain ⟨s1, s2⟩ := (gl k _ π.f v π.2).2.2.2.2.2.2.2.2.2.2.1 Z₁ h1 fun a ha b hb' =>
      hb a (Multiset.mem_add.2 (.inl ha)) b (Multiset.mem_add.2 (.inl hb'))
    obtain ⟨t1, t2⟩ := ih Z₂ h2 fun a ha b hb' => hb a (Multiset.mem_add.2 (.inr ha)) b (Multiset.mem_add.2 (.inr hb'))
    refine ⟨fun ρ hρ => (Multiset.mem_cons.1 hρ).elim (fun e => e ▸ s1) (t1 ρ), ?_⟩
    rw [Multiset.map_add, ← s2, ← t2]
    exact Multiset.cons_bind π A _
set_option maxHeartbeats 1600000 in
open CyclicBaseChange.T LocalLanglandsCorrespondence LocalLanglandsCorrespondence.bct in
/-- At a split place where the twisted form is spherical, so is the twisted base change, with the same Satake parameters;
form and character may both be ramified. -/
theorem baseChange_twist_spherical (d : CMQuaternionData) {σ χ π} (T : d.Tr σ χ π) (P : Ideal Zb) (hP : P.IsMaximal)
    (hs : conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP) {τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP))}
    (hτ : QuaternionJacquetLanglands.IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ) (S : τ.Sph)
    {A : Isob d.K} (uA : AutomorphicTensorProduct.Unit A) (W : WBC d.le {cf π two_pos} A) :
    SphI (twI χ A) (d.placeUnder₈ P hP) ∧ satI (twI χ A) (d.placeUnder₈ P hP) = AutomorphicTensorProduct.sat τ := by
  have gl : Glob := op.core.gl.glob
  have Z := op.op4.op3.supercuspidalCorrespondenceExists_holds
  have RS := op.op4.op3.recS
  obtain ⟨t, -, -, ex, st⟩ := M.locT d σ χ π P hP τ T hs hτ
  obtain ⟨z, e, b⟩ := ex S
  have uπ : AutomorphicTensorProduct.Unit ({cf π two_pos} : Isob d.F) := fun ρ h => by
    rw [Multiset.mem_singleton.1 h]; exact T.jl.1.1
  have R := ((op.op4.op3.X2' d.F d.K d.le (.inl d.tr) (.inr d.cm)) {cf π two_pos} A uπ uA).1 W P hP
  have w := bct.wI_twI Z gl LocalLanglandsCorrespondence.M.ri LocalLanglandsCorrespondence.M.rf RS χ A hP
  rw [R] at w
  have w2 := (wI_eq_sum_wc_sP Z gl RS hP (twI χ A)).symm.trans (w.trans t)
  have e' : sP (twI χ A) P hP = supp (cl (x := d.x P hP) τ) := by
    refine CMBaseChange.weilCharacter_injective galA Z (fun a m => ?_) (fun a m => ?_) w2
    · obtain ⟨ρ, -, m⟩ := Multiset.mem_bind.1 m
      refine LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp ?_ a m
      exact ((gl d.K _ ρ.f (d.placeUnder₈ P hP) ρ.2).2.2.2.1).symm ▸ ρ.2
    · rw [e] at m
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont _)
  have e2 : isobaricSupport (twI χ A) (d.placeUnder₈ P hP) =
      (Finset.univ.val.map z).map fun a => ch (nu (WeilDeligneTheory.ptV d.K (d.placeUnder₈ P hP)) a) := by
    have n : ∀ a, nu (WeilDeligneTheory.ptV d.K (d.placeUnder₈ P hP)) a = nu (d.x P hP) a := fun a =>
      UnitarySimilitudeShimura.FromSplitPrimes.normPowCharacter_placeBelow_eq hP a
    have m : (Finset.univ.val.map z).map (fun a => ch (nu (WeilDeligneTheory.ptV d.K (d.placeUnder₈ P hP)) a)) =
        Finset.univ.val.map fun a => ch (nu (d.x P hP) (z a)) :=
      (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun a _ => congrArg ch (n (z a)))
    exact (tg.localSupport_eq_isobaricSupport (twI χ A) P hP).symm.trans ((e'.trans e).trans m.symm)
  obtain ⟨s1, s2⟩ := spherical_of_support gl _ _ _ e2 fun a ha b' hb => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
    have hi := abs_lt.1 (b i)
    have hj := abs_lt.1 (b j)
    rw [Complex.sub_re, abs_lt]
    constructor <;> linarith
  refine ⟨s1, s2.trans ((Multiset.map_map _ _ _).trans ?_)⟩
  rw [st z S e]
  have hq : ((SymplecticTransfer.qv (d.placeUnder₈ P hP) : ℝ) : ℂ) = ((GaloisComparison.qq d.K P : ℕ) : ℂ) := by
    have h' : GaloisComparison.qq d.K P = Ideal.absNorm (d.placeUnder₈ P hP).asIdeal := BaseChangeAndInduction.q_pt (d.x P hP)
    rw [h']
    simp [SymplecticTransfer.qv]
    try rfl
  exact Multiset.map_congr rfl fun a _ => by simp only [Function.comp]; rw [hq]
end HilbertGaloisRepresentation.A
end
