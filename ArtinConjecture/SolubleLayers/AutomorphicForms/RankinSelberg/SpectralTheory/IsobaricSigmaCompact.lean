import ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.NormCharacterForm
import ArtinConjecture.GaloisFields.AutomorphicForms.CountabilityOfCuspForms.Main
import ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.SeparationFromSums
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CuspFormClasses
import ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
noncomputable section
namespace ArtinSoluble.X.A12
namespace XMeas
open ArtinGalois.Aut ArtinGalois.Pair ArtinGaloisProofs.sm2_count
variable {k : DworkFamily.St.Fld} [NumberField k] (Sg : Finset (RamanujanSelberg.Pl k))

abbrev Idx := Σ m : {m : ℕ // 0 < m}, {π : {π : AutomorphicRepresentationsGL.Cusp k (Fin m.1) // SimpleTraceFormula.Triv 1 π} // ∀ v ∉ Sg, (π.1.loc v).Sph}

instance : Countable (Idx Sg) :=
  have := fun m : {m : ℕ // 0 < m} => countable_triv k m.1 m.2 one_pos
  inferInstance

def par (i : Idx Sg) (t : ℝ) (v : RamanujanSelberg.Pl k) : Multiset ℂ := (RamanujanSelberg.satR i.2.1.1 v).map (· * (RamanujanSelberg.q v : ℂ) ^ (t * Complex.I))

def Has (f : RamanujanSelberg.Form k) (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) : Prop := ∃ ψ ∈ SatakeSpan f.φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat v ψ a

theorem q_ne (v : RamanujanSelberg.Pl k) : RamanujanSelberg.q v ≠ 0 := fun e => ArtinGaloisProofs.e_tw.sqrt_q_ne v (by simp [e])

theorem down (f : RamanujanSelberg.Form k) (s : Sph f.φ) (b : ∀ v ∉ Sg, Multiset ℂ) (h : ∀ v n, Has f v (b v n)) :
    ∃ (i : Idx Sg) (t : ℝ), i.1.1 = f.n ∧ ∀ v n, b v n = par Sg i t v := by
  obtain ⟨⟨⟨n, π⟩, pos, u⟩, e, hπ, -⟩ := RamanujanSelberg.dnF k f
  obtain rfl : n = f.n := e
  have key (v n) : (π.loc v).Sph ∧ RamanujanSelberg.satR π v = b v n := by
    obtain ⟨ψ, m, ne, sat⟩ := h v n
    obtain ⟨φ, c, hv, hu⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span m ne sat
    obtain ⟨⟨⟨n, ρ⟩, _⟩, e, hρ, -⟩ := RamanujanSelberg.dnF k ⟨_, f.pos, φ, c⟩
    obtain rfl : n = f.n := e
    obtain rfl : π = ρ := Z.Form.FC.cusp_eq_of_satake_eventually_eq₂ f.pos ((hu.and s).mono fun w ⟨k, a, h⟩ => (hπ w a h).2.trans (hρ w a (k a h)).2.symm)
    exact hρ v _ hv
  obtain ⟨t, ht⟩ := exists_triv π pos u 1
  exact ⟨⟨⟨f.n, pos⟩, ⟨_, ht⟩, fun v n => sph_tw _ _ _ (key v n).1⟩, t, rfl, fun v n => (key v n).2.symm.trans (satake_eq_map_satake_twistAbs π _ v (key v n).1)⟩

theorem up (i : Idx Sg) (t : ℝ) : ∃ f : RamanujanSelberg.Form k, Sph f.φ ∧ f.n = i.1.1 ∧ ∀ v ∉ Sg, Has f v (par Sg i t v) := by
  obtain ⟨f, e, h, -⟩ := RamanujanSelberg.up k (⟨⟨i.1.1, i.2.1.1⟩, i.1.2, unitary_of k _ one_pos i.2.1.2⟩ : AutomorphicRepresentationsGL.UC k)
  let g : RamanujanSelberg.Form k := ⟨f.n, f.pos, _, ArtinGaloisProofs.e_tw.cusp_twist (ArtinGaloisProofs.i1.chF t).cusp f.cusp⟩
  have s : ∀ v ∉ Sg, RamanujanSelberg.Sat v g.φ (par Sg i t v) := fun v n =>
    (congrArg _ (Multiset.map_congr rfl fun _ _ => mul_comm _ _)).mp (ArtinGaloisProofs.e_tw.sat_twist (ArtinGaloisProofs.i1.chF t).cusp (h v (i.2.2 v n)) (ArtinGaloisProofs.i1.normCharacterForm_satake t v))
  have sph : Sph g.φ := Sg.eventually_cofinite_notMem.mono fun v n => ⟨_, s v n⟩
  exact ⟨g, sph, e, fun v n => ⟨_, Submodule.subset_span ⟨sph, g.cusp, .of_forall fun _ _ => id⟩, g.cusp.ne, s v n⟩⟩

end XMeas

end ArtinSoluble.X.A12
