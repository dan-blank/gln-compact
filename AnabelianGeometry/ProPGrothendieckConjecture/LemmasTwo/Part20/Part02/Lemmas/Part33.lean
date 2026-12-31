import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part34

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {k : ℕ} {G : CuspidalGraphOfGroups Q k 0} {α : E →* MulAut Q} {P : Set (E × padicAbsGaloisGroup p)}
  {F : ClosedCurveField p} {W : CurveWithCusps F} {h : F.Au → Q} {A' : Subgroup Q} {r c : ℕ} {e : F.Au → ℤ_[p]} {d : Fin r → CurvesOverTowers.SheetWithZero 2 F}
theorem st_lev (p2 : p ≠ 2) (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (cu : IsProPGroupOfCurve G α P W h A') (ev : W.RankCuspCondition r c) (zf : IsZeroFamilyOffCusps W e d) (O' : OpenSubgroup Q) :
    ∃ (U : CurveWithCusps F) (j : ℕ) (e₁ : F.Au → ℤ_[p]), W.IsCoveringWithSameCusps U ∧ (∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O') ∧ U.IsPadicClass p e₁ ∧ e₁.Surjective ∧ Set.indicator U.J e = p ^ j • e₁ := by
  obtain ⟨H, oH, hH⟩ := cu.2.2.2.1 O'
  obtain ⟨U, le, rfl⟩ := (lv p F p2 W).1 H oH
  obtain ⟨j, e₁, hz, su, ind⟩ := (lf p F p2 W e r d U zf le).1 (st_r W p2 lv eV cu.1 ev)
  exact ⟨U, j, e₁, le, hH, hz, su, ind⟩
theorem st_val {U : CurveWithCusps F} {j : ℕ} {e₁ : F.Au → ℤ_[p]} (ind : Set.indicator U.J e = p ^ j • e₁) {s : F.Au} (hs : s ∈ U.J) : e s = (p : ℤ_[p]) ^ j * e₁ s := by
  have := congrFun ind s
  rw [Set.indicator_of_mem hs] at this
  simpa [nsmul_eq_mul] using this
theorem st_in {U : CurveWithCusps F} {e₁ : F.Au → ℤ_[p]} (hz : U.IsPadicClass p e₁) {s : F.Au} (h1 : e₁ s = 1) : s ∈ U.J := by
  by_contra n
  rw [hz.2.1 s n] at h1
  exact zero_ne_one h1
variable {O₀ : OpenSubgroup Q} {l₀ : O₀.toSubgroup →* Multiplicative ℤ_[p]}
theorem exists_value_eq_pow_on_inter (p2 : p ≠ 2) (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (cu : IsProPGroupOfCurve G α P W h A') (hA : A' ≤ O₀.toSubgroup) (ev : W.RankCuspCondition r c) (co : ∀ s ∈ W.J, ∀ y : O₀.toSubgroup, y = h s → e s = (l₀ y).toAdd) (zf : IsZeroFamilyOffCusps W e d)
    (O₂ : OpenSubgroup Q) : ∃ (a : ℕ) (y : O₀.toSubgroup), y.1 ∈ O₂ ∧ y.1 ∈ A' ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ a := by
  obtain ⟨U, j, e₁, -, hU, hz, su, ind⟩ := st_lev p2 lv eV lf cu ev zf O₂
  obtain ⟨s, h1⟩ := su 1
  have sU := st_in hz h1
  have sA : h s ∈ (A' : Set Q) := cu.2.2.1 ▸ Set.mem_image_of_mem h ((hU s).1 sU).1
  refine ⟨j, ⟨h s, hA sA⟩, ((hU s).1 sU).2, sA, ?_⟩
  rw [← co s ((hU s).1 sU).1 ⟨h s, hA sA⟩ rfl, st_val ind sU, h1, mul_one]
theorem le_of_padic_prime_pow_dvd {i j : ℕ} (h : (p : ℤ_[p]) ^ i ∣ (p : ℤ_[p]) ^ j) : i ≤ j :=
  (pow_dvd_pow_iff (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) PadicInt.prime_p.not_isUnit).1 h
theorem st_up (p2 : p ≠ 2) (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (cu : IsProPGroupOfCurve G α P W h A') (hA : A' ≤ O₀.toSubgroup) (ev : W.RankCuspCondition r c) (co : ∀ s ∈ W.J, ∀ y : O₀.toSubgroup, y = h s → e s = (l₀ y).toAdd) (zf : IsZeroFamilyOffCusps W e d)
    (cl1 : ∀ (O : OpenSubgroup Q) U, W.IsCoveringWithSameCusps U → (∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O) → IsProPGroupOfCurve G α P U h (O.toSubgroup ⊓ A')) {O₂ O : OpenSubgroup Q} (le₂ : O₂ ≤ O₀) (leO : O ≤ O₂) {l : O.toSubgroup →* Multiplicative ℤ_[p]} {m : ℕ}
    (mem : ∀ y (h : y ∈ O₂), y ∈ O ↔ (p : ℤ_[p]) ^ m ∣ (l₀ ⟨y, le₂ h⟩).toAdd) (dv : ∀ (y : O.toSubgroup) (z : O₀.toSubgroup), z.1 = y.1 → (l₀ z).toAdd = (p : ℤ_[p]) ^ m * (l y).toAdd)
    (wit : ∃ a ≤ m, ∃ y : O₀.toSubgroup, y.1 ∈ O₂ ∧ y.1 ∈ A' ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ a) :
    ∃ (U : CurveWithCusps F) (e₁ : F.Au → ℤ_[p]) (d₁ : Fin (r * U.J.relIndex W.J) → CurvesOverTowers.SheetWithZero 2 F), W.IsCoveringWithSameCusps U ∧ (∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O) ∧ IsProPGroupOfCurve G α P U h (O.toSubgroup ⊓ A') ∧ U.RankCuspCondition (r * U.J.relIndex W.J) c ∧ U.IsPadicClass p e₁ ∧
      (∀ s ∈ U.J, ∀ y : O.toSubgroup, y = h s → e₁ s = (l y).toAdd) ∧ IsZeroFamilyOffCusps U e₁ d₁ ∧ e₁.Surjective ∧ Set.indicator U.J e = p ^ m • e₁ := by
  obtain ⟨U, j, e₁, le, hU, hz, su, ind⟩ := st_lev p2 lv eV lf cu ev zf O
  have cuU := cl1 O U le hU
  have p0 : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : ∀ s (hs : s ∈ U.J), e s = (p : ℤ_[p]) ^ m * (l ⟨h s, ((hU s).1 hs).2⟩).toAdd := fun s hs => by
    rw [co s ((hU s).1 hs).1 ⟨h s, le₂ (leO ((hU s).1 hs).2)⟩ rfl]
    exact dv _ _ rfl
  have jm : j ≤ m := by
    obtain ⟨a, am, y, y2, yA, ya⟩ := wit
    have yv : (l₀ (y ^ p ^ (m - a))).toAdd = (p : ℤ_[p]) ^ m := by
      rw [map_pow, toAdd_pow, ya, nsmul_eq_mul, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel am]
    have yO : (y ^ p ^ (m - a)).1 ∈ O := (mem _ (pow_mem y2 _)).2 (yv ▸ dvd_rfl)
    have yI : (y ^ p ^ (m - a)).1 ∈ ((O.toSubgroup ⊓ A' : Subgroup Q) : Set Q) := ⟨yO, pow_mem yA _⟩
    rw [← cuU.2.2.1] at yI
    obtain ⟨s, sJ, hs⟩ := yI
    have := co s ((hU s).1 sJ).1 _ hs.symm
    rw [yv, st_val ind sJ] at this
    exact le_of_padic_prime_pow_dvd (Dvd.intro _ this)
  have mj : m ≤ j := by
    obtain ⟨s, h1⟩ := su 1
    have sJ := st_in hz h1
    have := hl s sJ
    rw [st_val ind sJ, h1, mul_one] at this
    exact le_of_padic_prime_pow_dvd (Dvd.intro _ this.symm)
  obtain rfl : j = m := le_antisymm jm mj
  obtain ⟨d₁, zf₁, -⟩ := (lf p F p2 W e r d U zf le).2 j e₁ hz ind
  refine ⟨U, e₁, d₁, le, hU, cuU, (eV p F p2 W).2 r c U ev le, hz, fun s hs y hy => ?_, zf₁, su, ind⟩
  obtain rfl : y = ⟨h s, ((hU s).1 hs).2⟩ := Subtype.ext hy
  exact mul_left_cancel₀ p0 ((st_val ind hs).symm.trans (hl s hs))
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
