import ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinSoluble.Z.Form
open Matrix Filter Topology
variable {n : ℕ}

structure InSeries {F : Type} [NormedField F] (χ : Fin n → Fˣ →* ℂˣ) (f : GL (Fin n) F → ℂ) : Prop where
  smooth : IsOpen {y | ∀ g, f (g * y) = f g}
  left : ∀ (b : GL (Fin n) F) (d : Fin n → Fˣ), b.1.BlockTriangular id → (∀ k, b.1 k k = d k) → ∀ g,
    f (b * g) = (∏ k, (‖(d k : F)‖ : ℂ) ^ ((n - 1) / 2 - k : ℂ) * χ k (d k)) * f g

namespace FullPrincipalSeries
open AutomorphicRepresentationsGL AutomorphicComparison LocalCoefficients SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open scoped TensorProduct
variable {x : WeilDeligneTheory.Pt} {χ : Fin n → x.Kˣ →* ℂˣ}

theorem mem_ind (E : (⨂[ℂ] i, (borelBlockCharacter x χ i).Y) ≃ₗ[ℂ] ℂ) (f) : f ∈ ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (borelBlockCharacter x χ) 0 ↔ InSeries χ fun g => E (f g) := by
  let u (i) : Unique ((AutomorphicRepresentationsGL.borel n).B i) := ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
  have dt (i) (l : GL ((AutomorphicRepresentationsGL.borel n).B i) x.K) : l.1.det = l.1 ⟨i, rfl⟩ ⟨i, rfl⟩ := det_eq_elem_of_subsingleton _ _
  have key (l : ∀ i, GL ((AutomorphicRepresentationsGL.borel n).B i) x.K) (y) :
      E ((∏ i, (‖(l i).1.det‖ : ℂ) ^ ((0 : Fin _ → ℂ) i + (AutomorphicRepresentationsGL.borel n).rho i)) • PiTensorProduct.map (fun i => (borelBlockCharacter x χ i).π (l i)) y) =
      (∏ k : Fin n, (‖((l k).det : x.K)‖ : ℂ) ^ ((n - 1) / 2 - k : ℂ) * χ k (l k).det) * E y := by
    have : PiTensorProduct.map (fun i => (borelBlockCharacter x χ i).π (l i)) = (∏ k : Fin n, (χ k (l k).det : ℂ)) • LinearMap.id := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun z => ?_)
      exact (PiTensorProduct.map_tprod _ z).trans ((PiTensorProduct.tprod ℂ).map_smul_univ (fun k => (χ k (l k).det : ℂ)) z)
    rw [this, LinearMap.smul_apply, smul_smul, map_smul, Finset.prod_mul_distrib]
    refine congrArg (fun c => c * _ * E y) (Finset.prod_congr rfl fun k _ => ?_)
    rw [Pi.zero_apply, zero_add, Lc.rho_borel]; rfl
  have sm : SymplecticTransfer.FSmooth f ↔ IsOpen {y | ∀ g, E (f (g * y)) = E (f g)} := by simp only [E.injective.eq_iff, SymplecticTransfer.FSmooth, funext_iff]; rfl
  rw [AutomorphicComparison.mem_parabolicInducedSpace]
  refine ⟨fun h => ⟨sm.1 h.1, fun b d t e g => ?_⟩, fun h => ⟨sm.2 h.1, fun l b g q => E.injective ?_⟩⟩
  · have D (k) : (GeneralLinearGroup.scalar ((AutomorphicRepresentationsGL.borel n).B k) (d k)).det = d k := Units.ext ((dt _ _).trans (diagonal_apply_eq _ _))
    rw [h.2 (fun i => GeneralLinearGroup.scalar _ (d i)) b g ⟨fun _ _ l => t l, fun i a a' => ?_⟩]
    · exact (key _ _).trans (by simp only [D])
    · rw [Subsingleton.elim a ⟨i, rfl⟩, Subsingleton.elim a' ⟨i, rfl⟩]
      exact (e i).trans (diagonal_apply_eq (fun _ => (d i).1) _).symm
  · exact (h.2 b (fun k => (l k).det) (fun _ _ => q.1 _ _) (fun k => (q.2 k ⟨k, rfl⟩ ⟨k, rfl⟩).trans (dt _ _).symm) g).trans (key _ _).symm

end FullPrincipalSeries
open FC Polynomial

variable {π : Form} {w : RamanujanSelberg.Pl π.K} {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n} {a : LocalCorrespondence.ArtinMapFamily} {χ : Fin π.f.n → (w.adicCompletion π.K)ˣ →* ℂˣ}

end ArtinSoluble.Z.Form
