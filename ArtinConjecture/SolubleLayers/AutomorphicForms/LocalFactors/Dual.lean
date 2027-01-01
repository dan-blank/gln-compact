import ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredients
noncomputable section
namespace ArtinSoluble.X.D10
open Filter ArtinSoluble.Z ArtinSoluble.Z.Form ArtinSoluble.Z.Form.FC
variable {p : ℕ} [Fact p.Prime] {π : Form}
open CyclicBaseChange.A.UnitaryCuspFormDual

theorem euler_eq_ofRoots_satake {P} (h : π.IsCusp P) : ∀ᶠ w in cofinite, 0 ∉ RamanujanSelberg.satR P w ∧ (RamanujanSelberg.satR P w).card = π.N ∧
    π.euler w = ofRoots ((RamanujanSelberg.satR P w).map (· * ((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ))) := by
  obtain _ | ⟨⟨w⟩⟩ := isEmpty_or_nonempty (RamanujanSelberg.Pl π.K)
  · exact .of_forall isEmptyElim
  obtain ⟨_, a, ε, r, _, L, -⟩ := π.exists_isPar w
  filter_upwards [TwistParameter.ae_sat P L] with w ⟨z, c, e⟩
  obtain ⟨Φ, d⟩ := exists_frob (LocalCorrespondence.lf w)
  refine ⟨z, c, Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun t n => ?_)⟩
  rw [Set.mem_setOf, ((TwistParameter.par_iff L h).2 (iso_refl _)).eval_euler d, e Φ d _ (mul_ne_zero n (Complex.cpow_ne_zero_iff.2 (.inl (q_ne _))))]
  simp only [ofRoots, Polynomial.eval_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun _ _ => by simp; ring)

end ArtinSoluble.X.D10
