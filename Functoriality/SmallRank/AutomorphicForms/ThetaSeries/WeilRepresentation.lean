import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
variable (C M) in
def ωA (ΦR : C.S) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (x : AdelicMetaplecticGroup C M) (y : Fin n → RR F S0) (z : Fin n → Af F S0) : ℂ :=
  ((∏ w, (C.re w).ω (x.1.1 w) (ΦR.1 w) fun i => evR w (y i)) *
    ∏ v, ((C.fin v).ω (x.1.2 v) (ΦR.2 v)).1 fun i => evS v (y i)) *
    ∏ᶠ v, ((M v).ω (x.2.1.2 v) (Φ v)).1 fun i => finiteAdeleEval v (z i)
variable {ΦR : C.S} {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem isKernelSign_mul_self {z : AdelicMetaplecticGroup C M} {e} (h : IsKernelSign C M z e) : e * e = 1 := by
  classical
  let p : ℂ → Prop := fun c => c * c = 1
  have h1 : p 1 := one_mul _
  have hm : ∀ a b, p a → p b → p (a * b) := fun a b ha hb => by
    simp only [p] at *; rw [mul_mul_mul_comm, ha, hb, one_mul]
  rw [h.2]
  refine hm _ _ (hm _ _ (Finset.prod_induction _ p hm h1 fun w _ => ?_)
    (Finset.prod_induction _ p hm h1 fun w _ => ?_)) (fp_ind p h1 hm fun w => ?_) <;>
  split_ifs <;> simp [p]
theorem γH_norm (a : AdelicGL F S0 (Fin n)) : ‖γH C M a‖ = 1 := by
  have hm : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖a * b‖ = 1 := fun _ _ h h' => by rw [norm_mul, h, h', one_mul]
  refine hm _ _ (hm _ _ (Finset.prod_induction _ (‖·‖ = 1) hm norm_one fun w _ => ?_)
    (Finset.prod_induction _ (‖·‖ = 1) hm norm_one fun w _ => ?_)) (fp_ind (‖·‖ = 1) norm_one hm fun w => ?_)
  · exact (C.re w).γψ_norm _ ((gl_det_isUnit a.1).map (evR w)).ne_zero
  · exact (C.fin w).γψ_norm _ ((gl_det_isUnit a.1).map (evS w)).ne_zero
  · exact (M w).γψ_norm _ ((gl_det_isUnit a.2).map (finiteAdeleEval w)).ne_zero
def nA (b : Sym n (RR F S0)) (b' : Sym n (Af F S0)) : GA F S0 n :=
  ((fun w => nS (symMap (evR w) b), fun v => nS (symMap (evS v) b)), nS b')
theorem exists_adelicSiegelUnipotent_eq {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) : ∃ b b', u = nA b b' := by
  obtain ⟨h1, h2, b, h3⟩ := exists_siegelUnipotent_components_of_mem_radical hu
  choose b1 h1 using h1
  choose b2 h2 using h2
  refine ⟨⟨Matrix.of fun i j => ((fun w => (b1 w).1 i j, fun v => (b2 v).1 i j) : RR F S0), ?_⟩, b,
    Prod.ext (Prod.ext (funext h1) (funext h2)) h3⟩
  ext i j : 1
  exact Prod.ext (funext fun w => congrFun (congrFun (b1 w).2 i) j)
    (funext fun w => congrFun (congrFun (b2 w).2 i) j)
theorem lift_eq {x y : AdelicMetaplecticGroup C M} (h : prH C M x = prH C M y) : ∃ z e, IsKernelSign C M z e ∧ x = z * y :=
  ⟨x * y⁻¹, _, ⟨by rw [metaplecticProjection_mul, metaplecticProjection_inv, h, mul_inv_cancel], rfl⟩, by group⟩
end SymplecticTransfer.AdelicThetaCover
