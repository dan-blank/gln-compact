import Functoriality.SmallRank.LFunctions.SatoTate.FusionRules
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.CasimirPositivity
import Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
section
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
section
variable {k : Fld} [NumberField k]
def sa (A : UC k) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := AutomorphicTensorProduct.sat (A.1.2.loc v)
def saI (S : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := S.bind (sa · v)
def wtP (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset ℝ := φ.bind fun a => a.1.elim (fun c => {c.2}) fun c => {c.2, c.2}
def pr (S T : Multiset (UC k)) : ℕ := (S.map fun A => T.count A).sum
def PlaceNorm₂ (v : AutomorphicTensorProduct.Pl k) : ℕ := Ideal.absNorm v.asIdeal
end
def WtE : Prop := (∀ (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (e e' : Bool) (τ : ℝ),
    wtP (SymmetricPowerDeduction.Loc.tenP (l := locR) φ {(.inl (e, τ), 0), (.inl (e', -τ), 0)}) = (wtP φ).map (· + τ) + (wtP φ).map (· - τ)) ∧
  ∀ (k : Fld) [NumberField k], (∀ (A : UC k) w, (wtP (A.1.2.parR w)).card = A.1.1) ∧
    (∀ w, wtP ((UC.one k).1.2.parR w) = {0}) ∧ (∀ᶠ v in cofinite, sa (UC.one k) v = {1}) ∧
    ∀ A : UC k, ∀ᶠ v in cofinite, (sa A v).card = A.1.1 ∧ ∀ a ∈ sa A v, a ≠ 0
def PoleOrd : Prop := ∀ (k : Fld) [NumberField k] (A B : UC k), ∀ᶠ S : Finset (AutomorphicTensorProduct.Pl k) in atTop, ∃ (L : ℂ → ℂ) (c : ℂ),
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} =>
    ((AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) (L s)) ∧ c ≠ 0 ∧
  Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ (if A = B then 1 else 0) * L s) (𝓝[>] 1) (𝓝 c)
def Pair : Prop := ∀ (k : Fld) [NumberField k] (S T S' T' : Multiset (UC k)),
  (∀ᶠ v in cofinite, AutomorphicTensorProduct.tens (saI S v) ((saI T v).map (·⁻¹)) = AutomorphicTensorProduct.tens (saI S' v) ((saI T' v).map (·⁻¹))) →
  pr S T = pr S' T'
def PlQ : Prop := ∃ e : AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K ≃ Nat.Primes, ∀ v, PlaceNorm₂ v = e v ∧ SymplecticTransfer.qv v = (e v : ℕ) ∧
  ‖((e v : ℕ) : AdelicSymplecticBasics.Fv MaassForm.RatAsTotallyRealField.K v)‖ = ((e v : ℕ) : ℝ)⁻¹
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinSatoTate
namespace Wt
open MaassForm
variable {F : Type} [Field F] [NumberField F]
theorem prime_cast (h : IsRat F) {p : ℕ} (hp : p.Prime) : Prime (p : 𝓞 F) := by
  have := (MulEquiv.prime_iff h.e.toMulEquiv (p := (p : ℤ))).2 (Nat.prime_iff_prime_int.1 hp)
  simpa using this
theorem absNorm_of_mem (h : IsRat F) {p : ℕ} (hp : p.Prime) (v : AdelicSymplecticBasics.Pl F) (hm : (p : 𝓞 F) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = p := by
  have hP := prime_cast h hp
  have hpr : (Ideal.span {(p : 𝓞 F)}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hmax : (Ideal.span {(p : 𝓞 F)}).IsMaximal :=
    hpr.isMaximal (by simpa using hP.ne_zero)
  have e : Ideal.span {(p : 𝓞 F)} = v.asIdeal :=
    hmax.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hm)
  have h1 : Module.finrank ℤ (𝓞 F) = 1 := by
    rw [← (h.e.toAddEquiv.toIntLinearEquiv).finrank_eq]; simp
  have h2 : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
  rw [← e, Ideal.absNorm_span_singleton, h2, Algebra.norm_algebraMap, h1]; simp
theorem exists_prime (v : AdelicSymplecticBasics.Pl F) (N : ℕ) : N ≠ 0 → ‖(N : AdelicSymplecticBasics.Fv F v)‖ < 1 →
    ∃ p : ℕ, p.Prime ∧ ‖(p : AdelicSymplecticBasics.Fv F v)‖ < 1 := by
  induction N using Nat.recOnMul with
  | zero => exact fun h => (h rfl).elim
  | one => intro _ h; simp at h
  | prime p hp => exact fun _ h => ⟨p, hp, h⟩
  | mul a b ha hb =>
    intro h0 h
    have a0 : a ≠ 0 := left_ne_zero_of_mul h0
    have b0 : b ≠ 0 := right_ne_zero_of_mul h0
    by_cases h1 : ‖(a : AdelicSymplecticBasics.Fv F v)‖ < 1
    · exact ha a0 h1
    by_cases h2 : ‖(b : AdelicSymplecticBasics.Fv F v)‖ < 1
    · exact hb b0 h2
    rw [Nat.cast_mul, norm_mul] at h
    nlinarith [not_lt.1 h1, not_lt.1 h2]
theorem place_bij (h : IsRat F) : ∃ g : Nat.Primes → AdelicSymplecticBasics.Pl F, Function.Bijective g ∧
    ∀ p : Nat.Primes, ‖((p : ℕ) : AdelicSymplecticBasics.Fv F (g p))‖ = ((p : ℕ) : ℝ)⁻¹ := by
  choose g _ _ h1 h2 h3 using fun p : Nat.Primes => h.place p p.2
  have lt : ∀ p : Nat.Primes, ‖((p : ℕ) : AdelicSymplecticBasics.Fv F (g p))‖ < 1 := fun p => by
    rw [h1]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
  refine ⟨g, ⟨fun p q e => ?_, fun v => ?_⟩, h1⟩
  · by_contra hne
    have hd : ¬ (p : ℕ) ∣ q := fun hd => hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 hd))
    have := h3 p q hd
    rw [e] at this
    exact (lt q).ne this
  · have hN : ‖((Ideal.absNorm v.asIdeal : ℕ) : AdelicSymplecticBasics.Fv F v)‖ < 1 :=
      (norm_nat_lt v _).2 (by simpa using Ideal.absNorm_mem v.asIdeal)
    obtain ⟨p, hp, hl⟩ := exists_prime v _ (by
      simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot) hN
    refine ⟨⟨p, hp⟩, ?_⟩
    by_contra hne
    exact hl.ne (h2 ⟨p, hp⟩ v (Ne.symm hne))
theorem plQ : PlQ := by
  obtain ⟨g, hb, hn⟩ := place_bij (F := MaassForm.RatAsTotallyRealField.K) stArith.1
  let e := Equiv.ofBijective g hb
  refine ⟨e.symm, fun v => ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective v
  have hl : ((p : ℕ) : 𝓞 MaassForm.RatAsTotallyRealField.K) ∈ (e p).asIdeal := (norm_nat_lt _ _).1 (by
    change ‖((p : ℕ) : AdelicSymplecticBasics.Fv _ (g p))‖ < 1
    rw [hn]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt))
  have ha := absNorm_of_mem stArith.1 p.2 (e p) hl
  rw [Equiv.symm_apply_apply]
  exact ⟨ha, by simp [SymplecticTransfer.qv, ha], hn p⟩
end Wt
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate
namespace RankTwoTensorProduct₂
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
variable {k : Fld} [NumberField k]

def Has (S₀ : Finset (AutomorphicTensorProduct.Pl k)) (X : AutomorphicTensorProduct.Pl k → Multiset ℂ) (e : ℕ) : Prop := ∃ (L : ℂ → ℂ) (c : ℂ),
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S₀} =>
    ((X v.1).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) (L s)) ∧ c ≠ 0 ∧
  Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ e * L s) (𝓝[>] 1) (𝓝 c)

theorem has_zero (S₀ : Finset (AutomorphicTensorProduct.Pl k)) : Has S₀ (fun _ => 0) 0 :=
  ⟨fun _ => 1, 1, fun s _ => by simp, one_ne_zero, by simp⟩

theorem has_add {S₀ : Finset (AutomorphicTensorProduct.Pl k)} {X Y : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e f : ℕ}
    (hX : Has S₀ X e) (hY : Has S₀ Y f) : Has S₀ (fun v => X v + Y v) (e + f) := by
  obtain ⟨L, c, h, hc, t⟩ := hX
  obtain ⟨L', c', h', hc', t'⟩ := hY
  refine ⟨fun s => L s * L' s, c * c', fun s hs => ?_, mul_ne_zero hc hc', ?_⟩
  · simpa [Multiset.map_add, Multiset.prod_add, mul_inv, mul_comm] using (h s hs).mul (h' s hs)
  · refine (t.mul t').congr fun s => ?_
    ring

theorem has_congr {S₀ : Finset (AutomorphicTensorProduct.Pl k)} {X Y : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e f : ℕ}
    (hXY : ∀ v, v ∉ S₀ → X v = Y v) (hef : e = f) (hX : Has S₀ X e) : Has S₀ Y f := by
  subst hef
  obtain ⟨L, c, h, hc, t⟩ := hX
  refine ⟨L, c, fun s hs => ?_, hc, t⟩
  have : (fun v : {v // v ∉ S₀} => ((Y v.1).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) =
      fun v : {v // v ∉ S₀} => ((X v.1).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹ := by
    funext v; rw [hXY v.1 v.2]
  rw [this]; exact h s hs

theorem not_lt_of {S₀ : Finset (AutomorphicTensorProduct.Pl k)} {X : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e f : ℕ}
    (hX : Has S₀ X e) (hY : Has S₀ X f) : ¬ e < f := by
  intro hlt
  obtain ⟨L, c, h, hc, t⟩ := hX
  obtain ⟨L', c', h', hc', t'⟩ := hY
  have h0 : Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ (f - e)) (𝓝[>] 1) (𝓝 0) := by
    have : Continuous fun s : ℝ => ((s : ℂ) - 1) ^ (f - e) := by fun_prop
    have h1 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa [Nat.sub_ne_zero_of_lt hlt] using h1
  have h2 := h0.mul t
  rw [zero_mul] at h2
  have h3 : (fun s : ℝ => ((s : ℂ) - 1) ^ (f - e) * (((s : ℂ) - 1) ^ e * L s)) =ᶠ[𝓝[>] 1]
      fun s : ℝ => ((s : ℂ) - 1) ^ f * L' s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < (s : ℂ).re := by simpa using hs
    rw [(h s hs').unique (h' s hs'), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
  exact hc' (tendsto_nhds_unique (h2.congr' h3) t').symm

theorem has_unique {S₀ : Finset (AutomorphicTensorProduct.Pl k)} {X : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e f : ℕ}
    (hX : Has S₀ X e) (hY : Has S₀ X f) : e = f :=
  le_antisymm (not_lt.1 (not_lt_of hY hX)) (not_lt.1 (not_lt_of hX hY))

theorem tens_add_left₂ (s s' t : Multiset ℂ) : AutomorphicTensorProduct.tens (s + s') t = AutomorphicTensorProduct.tens s t + AutomorphicTensorProduct.tens s' t :=
  Multiset.add_bind _ _ _

theorem tens_add_right₂ (s t t' : Multiset ℂ) : AutomorphicTensorProduct.tens s (t + t') = AutomorphicTensorProduct.tens s t + AutomorphicTensorProduct.tens s t' := by
  simp [AutomorphicTensorProduct.tens, Multiset.map_add, Multiset.bind_add]

theorem has_col {S₀ : Finset (AutomorphicTensorProduct.Pl k)} (A : UC k) (T : Multiset (UC k))
    (h : ∀ B ∈ T, Has S₀ (fun v => AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))) (if A = B then 1 else 0)) :
    Has S₀ (fun v => AutomorphicTensorProduct.tens (sa A v) ((saI T v).map (·⁻¹))) (T.count A) := by
  induction T using Multiset.induction_on with
  | empty => exact has_congr (fun v _ => by simp [saI, AutomorphicTensorProduct.tens]) (by simp) (has_zero S₀)
  | cons B T ih =>
    refine has_congr (fun v _ => ?_) ?_ (has_add (h B (Multiset.mem_cons_self _ _))
      (ih fun C hC => h C (Multiset.mem_cons_of_mem hC)))
    · simp [saI, Multiset.map_add, tens_add_right₂]
    · rw [Multiset.count_cons]; simp [add_comm]

theorem has_all {S₀ : Finset (AutomorphicTensorProduct.Pl k)} (S T : Multiset (UC k))
    (h : ∀ A ∈ S, ∀ B ∈ T, Has S₀ (fun v => AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))) (if A = B then 1 else 0)) :
    Has S₀ (fun v => AutomorphicTensorProduct.tens (saI S v) ((saI T v).map (·⁻¹))) (pr S T) := by
  induction S using Multiset.induction_on with
  | empty => exact has_congr (fun v _ => by simp [saI, AutomorphicTensorProduct.tens]) (by simp [pr]) (has_zero S₀)
  | cons A S ih =>
    refine has_congr (fun v _ => ?_) ?_ (has_add (has_col A T (h A (Multiset.mem_cons_self _ _)))
      (ih fun C hC => h C (Multiset.mem_cons_of_mem hC)))
    · simp [saI, tens_add_left₂]
    · simp [pr]

end RankTwoTensorProduct₂

theorem pair (h : PoleOrd) : Pair := by
  intro k _ S T S' T' hs
  have hfin := Filter.eventually_cofinite.1 hs
  have hev : ∀ᶠ S₀ : Finset (AutomorphicTensorProduct.Pl k) in atTop, hfin.toFinset ≤ S₀ ∧
      ∀ A ∈ (S + S').toFinset, ∀ B ∈ (T + T').toFinset,
        RankTwoTensorProduct₂.Has S₀ (fun v => AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))) (if A = B then 1 else 0) :=
    (eventually_ge_atTop _).and ((Filter.eventually_all_finset _).2 fun A _ =>
      (Filter.eventually_all_finset _).2 fun B _ => h k A B)
  obtain ⟨S₀, hb, hp⟩ := hev.exists
  have h1 := RankTwoTensorProduct₂.has_all S T fun A hA B hB => hp A (by simp [hA]) B (by simp [hB])
  have h2 := RankTwoTensorProduct₂.has_all S' T' fun A hA B hB => hp A (by simp [hA]) B (by simp [hB])
  refine RankTwoTensorProduct₂.has_unique (RankTwoTensorProduct₂.has_congr (fun v hv => ?_) rfl h1) h2
  by_contra hne
  exact hv (hb (by simpa using hne))

end ArtinSatoTate
end
end
