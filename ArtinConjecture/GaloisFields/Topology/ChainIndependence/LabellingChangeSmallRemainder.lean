import ArtinConjecture.GaloisFields.Statements.ChainIndependence.SmallRemainder
import ArtinConjecture.GaloisFields.Topology.ChainIndependence.LabellingChange
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelChangeShort
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinGaloisProofs.LabelChange

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem not_spans_drop_of_short_of_small_four (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) {c : ℝ} (hc : c < 1 / (2 * (N : ℝ))) {L : X.Z → GL (Fin N) K}
    (hL : IsLabelling₂ X L) (hS : X.Std) {d : ℕ} (σ : Fin d → X.Z)
    (hσ : Good X σ) (hsm : ArtinGalois.FactorFourRemainder.Small4 X σ) (hsh : ∀ i, X.Short c (σ i)) (n : ℕ) :
    ¬ ArtinSoluble.L.Op.Spans ((List.ofFn fun i => L (σ i)).drop n) := by
  intro hsp
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 := hsp (Pi.single ⟨0, X.pos⟩ 1) (by simp)
    have := congrFun h0 ⟨0, X.pos⟩
    simp at this
  · set i₀ : Fin d := ⟨0, hd⟩
    let v : Fin d → Fin N → K := fun j => col (L (σ j)) ⟨0, X.pos⟩
    have hN2 : 2 ≤ N := by
      by_contra hN
      have hN1 : N = 1 := by have := X.pos; omega
      subst hN1
      obtain ⟨u, hu0, huin, hulen⟩ := hsh i₀
      obtain ⟨x, hx0, hx⟩ := hH K 1 X (σ i₀) 1 (fun _ => u) hS (hσ.1 i₀) (fun _ => huin)
        (fun _ => lt_trans hulen (lt_of_lt_of_le hc (by norm_num)))
      have h := hx 0
      simp only [dotProduct, Fin.sum_univ_one] at h
      rcases mul_eq_zero.1 h with h | h
      · exact hx0 (funext fun i => by rw [Fin.eq_zero i]; exact h)
      · exact hu0 (funext fun i => by rw [Fin.eq_zero i]; exact h)
    have hc4 : 4 * c < 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have h3 : 1 / (2 * (N : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hv : ∀ j, Setup.InLat (σ i₀).2.out (v j) ∧ X.scaleFreeLength (σ i₀) (v j) < 1 := by
      intro j
      obtain ⟨_, hin, hmin⟩ := hL.2 (σ j) (hσ.1 j)
      obtain ⟨u, hu0, huin, hulen⟩ := hsh j
      have h1 : X.scaleFreeLength (σ j) (v j) < c := lt_of_le_of_lt (hmin u hu0 huin) hulen
      have h2 := hsm i₀ j (v j)
      refine ⟨?_, by linarith⟩
      rw [hσ.2 i₀ j]; exact hin
    obtain ⟨x, hx0, hx⟩ := hH K N X (σ i₀) d v hS (hσ.1 i₀) (fun j => (hv j).1) (fun j => (hv j).2)
    refine hx0 (hsp x fun γ hγ i hi => ?_)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hγ)
    obtain rfl : i = ⟨0, X.pos⟩ := Fin.ext hi
    exact hx j

end

end ArtinGaloisProofs.LabelChangeShort
