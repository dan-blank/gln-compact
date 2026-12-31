import ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Weil
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.Tilt
noncomputable section
namespace ArtinSoluble.P.Honda
open Filter Topology Phase Finset
variable {p f : ℕ} [hp : Fact p.Prime] {C κ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [Field κ] [Fintype κ] [CharP κ p] {B : Boundary p C}
local notation "𝔬" => WittVector p κ

variable (B f κ) in
structure Dat where
  hf : 2 ≤ f
  hκ : Fintype.card κ = p ^ f
  τ₀ : κ →+* B.k

namespace Dat
variable (D : Dat f κ B)

def TiltIntegralType : IntegralType p f 𝔬 B.T := ⟨base_witt D.hf D.hκ, (B.jT.comp D.τ₀).comp WittVector.constantCoeff, fun _ => norm_emb_le (B.jT.comp D.τ₀) _⟩
def CompleteFieldIntegralType (j : ℕ) : IntegralType p f 𝔬 C := ⟨base_witt D.hf D.hκ, B.type D.τ₀ j, fun _ => B.norm_j _⟩

theorem type_teich (j : ℕ) (a : κ) : B.type D.τ₀ j (WittVector.teichmuller p a) = B.sharp (B.jT (D.τ₀ a)) ^ p ^ j := by
  simp [Boundary.type, B.sharp_tiltMap_eq_teichmuller, iterateFrobenius_def]

theorem cg_type {j : ℕ} {l : ℤ} (h : (f : ℤ) ∣ l - j) (a : 𝔬) : SharpCongruentModP (frobeniusZPow p l (D.TiltIntegralType.τ a)) ((D.CompleteFieldIntegralType j).τ a) := by
  obtain ⟨i, hi⟩ := h
  have h1 (n : ℕ) : frobeniusZPow p (f * n) (D.TiltIntegralType.τ a) = D.TiltIntegralType.τ a := by
    rw [← Nat.cast_mul, frobeniusIterate_natCast, pow_mul, ← D.hκ]
    exact ((B.jT.comp D.τ₀).map_pow _ _).symm.trans (congrArg (B.jT.comp D.τ₀) (FiniteField.pow_card_pow n (a.coeff 0)))
  have h2 : frobeniusZPow p (f * i) (D.TiltIntegralType.τ a) = D.TiltIntegralType.τ a := by
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · exact h1 n
    · simpa using (congrArg (frobeniusZPow p (f * -n)) (h1 n)).symm
  rw [eq_add_of_sub_eq' hi, ← frobenius_frobenius, h2, frobeniusIterate_natCast]
  obtain ⟨b, hb⟩ := (p_dvd_iff (WittVector.teichmuller p (a.coeff 0) - a)).2 (by rw [map_sub]; simp)
  replace hb := congrArg (B.type D.τ₀ j) hb
  rw [map_sub, type_teich, map_mul, map_natCast] at hb
  exact ((SharpCongruentModP.self (D.TiltIntegralType.le a)).pow _).right ((congrArg norm hb).trans_le (nmul' le_rfl (B.norm_j _)))

def lift (j : ℕ) (l : ℤ) (x : D.TiltIntegralType.Pt) : (D.CompleteFieldIntegralType j).Pt := ⟨_, sharp_lt x.lt l⟩
theorem cg_lift (j : ℕ) (l : ℤ) (x : D.TiltIntegralType.Pt) : SharpCongruentModP (frobeniusZPow p l x.c) (D.lift j l x).c := .self (norm_frobenius_le_one₂ x.lt.le l)

theorem linear (n : ℕ) {j : ℕ} {l : ℤ} (h : (f : ℤ) ∣ l - j) (a : 𝔬) (x y : D.TiltIntegralType.Pt) :
    TwoSidedLogarithm f B n l (a • x + y).c = B.type D.τ₀ j a * TwoSidedLogarithm f B n l x.c + TwoSidedLogarithm f B n l y.c := by
  induction n generalizing j l with
  | zero =>
    have t (x : D.TiltIntegralType.Pt) := tendsto_hondaLog_twoSidedLogarithm (l := l) D.hf x.lt (fun k => (D.lift j (l - f * k) x).lt) fun _ => D.cg_lift ..
    refine tendsto_nhds_unique (tendsto_hondaLog_twoSidedLogarithm D.hf (a • x + y).lt (fun k => (a • D.lift j (l - f * k) x + D.lift j (l - f * k) y).lt)
      fun k => SharpCongruentModP.law (D.cg_type (by rw [sub_right_comm]; exact h.sub (by simp))) a (D.cg_lift ..) (D.cg_lift ..))
      ((((t x).const_mul _).add (t y)).congr fun k => ?_)
    rw [IntegralType.Pt.c_op, (mixed B D.hf).hondaLog_law _ _ (IntegralType.Pt.lt _) (IntegralType.Pt.lt _), show (D.CompleteFieldIntegralType j).τ = B.type D.τ₀ j from rfl]; ring
  | succ n ih =>
    obtain ⟨k, hk⟩ : ∃ k, k + 1 = j + f := ⟨j + f - 1, by have := D.hf; omega⟩
    have : B.ς (B.type D.τ₀ k a) = B.type D.τ₀ j a := (B.ς_j _).trans (congrArg B.j (WittVector.ext fun i => by
      simp only [WittVector.coeff_frobenius_charP, WittVector.map_coeff, RingHom.comp_apply, iterateFrobenius_def]
      rw [← map_pow, ← pow_mul, ← pow_succ, hk, pow_add, pow_mul, ← D.hκ, FiniteField.pow_card]))
    simp only [twoSidedLogarithm_succ]
    rw [ih (j := k) ((h.sub dvd_rfl).trans (dvd_of_eq (by omega))), map_add, map_mul, this]

end Dat
end ArtinSoluble.P.Honda
