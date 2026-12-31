import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_gam
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  unfold LocalCorrespondence.LF.q
  exact_mod_cast fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)

theorem iteratedAverage_mem_whittakerModel (h : WhittakerAverageMemModel) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r : ℕ) (lv : ℕ → ℕ) (σ : LocalCorrespondence.Irr x n)
    (W : x.G n → ℂ) (hW : W ∈ σ.Wh D.ψ) : iteratedColumnAverage D n r lv W ∈ σ.Wh D.ψ := by
  unfold iteratedColumnAverage
  generalize List.range (n - r - 1) = l
  induction l generalizing W with
  | nil => exact hW
  | cons i l ih => exact ih _ ((h x D n σ W hW).1 _ _ _)

theorem quot_eq {x : LocalCorrespondence.LF} {P e : ℂ → ℂ} (p p' : Polynomial ℂ) (N : ℕ)
    (he : ∀ s, e s * ((x.q : ℂ) ^ s) ^ N = p.eval ((x.q : ℂ) ^ s))
    (hP : ∀ s, P s = p'.eval ((x.q : ℂ) ^ (-s))) (c : ℝ)
    (h : ∀ s : ℂ, c < s.re → e s = P (1 / 2 + s)) : ∀ s, e s = P (1 / 2 + s) := by
  have hq := q_ne x
  have he' : e = fun s => p.eval ((x.q : ℂ) ^ s) / ((x.q : ℂ) ^ s) ^ N := by
    funext s
    rw [eq_div_iff (pow_ne_zero _ (by simp [Complex.cpow_eq_zero_iff, hq]))]
    exact he s
  have hd1 : Differentiable ℂ e := by
    rw [he']
    intro s
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (x.q : ℂ) ^ s) s :=
      differentiableAt_id.const_cpow (Or.inl hq)
    exact ((p.differentiableAt).comp s h1).div (h1.pow N)
      (pow_ne_zero _ (by simp [Complex.cpow_eq_zero_iff, hq]))
  have hd2 : Differentiable ℂ (fun s => P (1 / 2 + s)) := by
    intro s
    simp only [hP]
    exact (p'.differentiableAt).comp s
      (((differentiableAt_id.const_add (1 / 2 : ℂ)).neg).const_cpow (Or.inl hq))
  have hev : e =ᶠ[𝓝 ((c + 1 : ℝ) : ℂ)] fun s => P (1 / 2 + s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show c < (((c + 1 : ℝ) : ℂ)).re by simp)] with s hs
    exact h s hs
  intro s
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => hd1.analyticAt z) (fun z _ => hd2.analyticAt z) hev) s

end ArtinGaloisProofs.a5x_gam
