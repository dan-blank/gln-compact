import ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
import ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.IntegralBase
import ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.DualLattices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open ArtinAllFields ArtinAllFields.EF.An.Overconvergence
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]

variable (F) in
def IsHolder {R : Type} [CommRing R] (h a : ℕ) (Ω : GL (Fin N) K × GL (Fin N) K → R) : Prop := ∀ (d : GL (Fin N) K × GL (Fin N) K →₀ ℤ) (e : ℕ),
  (∀ g ∈ base N F h, ‖d.sum fun k n => n * g k‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) → (p : R) ^ e ∣ d.sum fun k n => n * Ω k

namespace HolderOverconvergence
variable {R R' J : Type} [CommRing R] [CommRing R'] {h a e : ℕ} {Ω : GL (Fin N) K × GL (Fin N) K → R}

theorem sum_single {X B : Type} [CommRing B] (j : B →+* R) (T : Finset J) (d : J → B) (x : J → X) (f : X → R) :
    ((∑ i ∈ T, Finsupp.single (x i) (d i)).sum fun k n => j n * f k) = ∑ i ∈ T, j (d i) * f (x i) := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]; simp

theorem hol_sum (H : IsHolder F h a Ω) (T : Finset J) (d : J → ℤ) (x : J → GL (Fin N) K × GL (Fin N) K)
    (k : ∀ g ∈ base N F h, ‖∑ j ∈ T, d j * g (x j)‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) : (p : R) ^ e ∣ ∑ j ∈ T, d j * Ω (x j) := by
  have s (R : Type) [CommRing R] := sum_single (Int.castRingHom R) T d x
  simp only [eq_intCast] at s
  simp only [← s] at k ⊢
  exact H _ e k

theorem hol_sub (H : IsHolder F h a Ω) {x y} (k : ∀ g ∈ base N F h, ‖g x - g y‖ ≤ (p : ℝ)⁻¹ ^ (a * e)) : (p : R) ^ e ∣ Ω x - Ω y := by
  simpa [sub_eq_add_neg] using hol_sum (e := e) H .univ ![1, -1] ![x, y] (by simpa [sub_eq_add_neg] using k)

theorem hol_zero [PComplete p R] (H : IsHolder F h a Ω) {k} (n : k ∉ Vec.cpt K N ×ˢ Vec.cpt K N) : Ω k = 0 :=
  eq_zero (p := p) fun e => by simpa using H (.single k 1) e fun g hg => by simp [base_zero hg n]

theorem hol_map (H : IsHolder F h a Ω) (j : R →+* R') : IsHolder F h a (j ∘ Ω) := fun d e k => by simpa [map_finsuppSum] using map_dvd j (H d e k)

theorem hol_base {Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K} (H : algebraMap _ ℂ_[p] ∘ Ω ∈ base N F h) : IsHolder F h 1 Ω := fun d e k =>
  dvd_iff.2 (by simpa only [map_finsuppSum, map_mul, map_intCast, one_mul, Function.comp_apply] using k _ H)

variable (N F R h a) in
def hol : Submodule R (GL (Fin N) K × GL (Fin N) K → R) where
  carrier := {Ω | IsHolder F h a Ω}
  zero_mem' _ _ _ := by simp
  add_mem' x y d e k := by simpa only [Pi.add_apply, mul_add, Finsupp.sum_add] using (x d e k).add (y d e k)
  smul_mem' r _ x d e k := by simpa only [Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum, mul_left_comm r] using (x d e k).mul_left r

theorem p_mem : (p : E.𝔸 Λ) ∈ E.𝕀 Λ := by
  rw [← map_natCast (algebraMap (Iwasawa Λ G) _)]; exact Ideal.mem_map_of_mem _ (E.natCast_mem_I Λ)

theorem isCont {f : GL (Fin N) K → E.𝔸 Λ} (z : ∀ x ∉ Vec.cpt K N, f x = 0) (k : ∀ e x, ∀ u ∈ lev K N (h + a * e), (p : E.𝔸 Λ) ^ e ∣ f (x * u) - f x) :
    EF.Op.IsCont (E.𝕀 Λ) f := ⟨.intro Vec.RationalInterpolation.isCompact_cpt z, fun e => (IsLocallyConstant.iff_eventually_eq _).2 fun x => (ev_lev x (h + a * e)).mono <| by
  rintro _ ⟨u, hu, rfl⟩
  exact Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ (k e x u hu) (Ideal.pow_mem_pow p_mem e))⟩

theorem mu_dvd {f g : GL (Fin N) K → E.𝔸 Λ} (hf : EF.Op.IsCont (E.𝕀 Λ) f) (hg : EF.Op.IsCont (E.𝕀 Λ) g) {z} (k : ∀ x, z ∣ f x - g x) (α) :
    z ∣ mu F s S Λ f α - mu F s S Λ g α := by
  have := mu_mem (F := F) (s := s) (S := S) (MeasureScalarRules.cont_add hf (MeasureScalarRules.cont_smul hg (-1))) (I := .span {z})
    (fun x => Ideal.mem_span_singleton.2 (by simpa [sub_eq_add_neg] using k x)) α
  rw [mu_add hf (MeasureScalarRules.cont_smul hg _), mu_smul hg, Ideal.mem_span_singleton] at this
  simpa [sub_eq_add_neg] using this

section
variable {Ω Ω' : GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ} (H : IsHolder F h a Ω)
include H

theorem zero₁ {x y} (n : ¬ (x ∈ Vec.cpt K N ∧ y ∈ Vec.cpt K N)) : Ω (x, y) = 0 :=
  have : PComplete p (E.𝔸 Λ) := .of_mem (E.𝕀 Λ) p_mem; hol_zero H n

theorem cont₁ (x) : EF.Op.IsCont (E.𝕀 Λ) fun y => Ω (x, y) := isCont (h := h) (a := a) (fun _ n => zero₁ H (n ·.2))
  fun e y u hu => hol_sub H fun g hg => by simpa only [mul_one] using base_cong hg (x, y) (one_mem _) hu

theorem zero₂ (β x) (n : x ∉ Vec.cpt K N) : mu F s S Λ (fun y => Ω (x, y)) β = 0 :=
  Ideal.mem_bot.1 (mu_mem (cont₁ H x) (fun _ => Ideal.mem_bot.2 (zero₁ H (n ·.1))) β)

theorem cont₂ (β) : EF.Op.IsCont (E.𝕀 Λ) fun x => mu F s S Λ (fun y => Ω (x, y)) β := isCont (h := h) (a := a) (zero₂ H β) fun e x u hu =>
  mu_dvd (cont₁ H _) (cont₁ H _) (fun y => hol_sub H fun g hg => by simpa only [mul_one] using base_cong hg (x, y) hu (one_mem _)) β

theorem mu₂_add (H' : IsHolder F h a Ω') (α β) : PairMeasure F S s (Ω + Ω') α β = PairMeasure F S s Ω α β + PairMeasure F S s Ω' α β := by
  have k {s} {f g : GL (Fin N) K → E.𝔸 Λ} (hf hg α) : mu F s S Λ (fun x => f x + g x) α = mu F s S Λ f α + mu F s S Λ g α := congrFun (mu_add (f := f) (g := g) hf hg) α
  simp only [PairMeasure, Pi.add_apply, k (cont₁ H _) (cont₁ H' _), k (cont₂ H β) (cont₂ H' β)]

theorem mu₂_smul (z : E.𝔸 Λ) (α β) : PairMeasure F S s (z • Ω) α β = z * PairMeasure F S s Ω α β := by
  have k {s} {f : GL (Fin N) K → E.𝔸 Λ} (hf α) : mu F s S Λ (fun x => z * f x) α = z * mu F s S Λ f α := congrFun (mu_smul (f := f) hf z) α
  simp only [PairMeasure, Pi.smul_apply, smul_eq_mul, k (cont₁ H _), k (cont₂ H β)]

end

theorem mu₂_sum {Ω : J → GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ} (H : ∀ j, IsHolder F h a (Ω j)) (z : J → E.𝔸 Λ) (T : Finset J) (α β) :
    IsHolder F h a (∑ j ∈ T, z j • Ω j) ∧ PairMeasure F S s (∑ j ∈ T, z j • Ω j) α β = ∑ j ∈ T, z j * PairMeasure F S s (Ω j) α β := by
  let M := hol N F (E.𝔸 Λ) h a
  induction T using Finset.cons_induction with
  | empty => exact ⟨M.zero_mem, by simpa using mu₂_smul (S := S) (s := s) M.zero_mem 0 α β⟩
  | cons j T _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, mu₂_add (M.smul_mem (z j) (H j)) ih.1, mu₂_smul (H j), ih.2]
    exact ⟨M.add_mem (M.smul_mem _ (H j)) ih.1, rfl⟩

end HolderOverconvergence
end ArtinAllFieldsProofs.AnalyticPairing
