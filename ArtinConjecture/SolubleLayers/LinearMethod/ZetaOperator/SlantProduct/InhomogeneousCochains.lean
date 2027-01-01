import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.SlantProduct.CapProduct

noncomputable section
open Matrix Function
namespace ArtinSoluble.L.Op.Slant
open Z.K
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
variable {K : Type} [Field K] [NumberField K] {N r : ℕ} {R δ δ' δ'' A B I I' : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] [Fintype δ''] [DecidableEq δ'']
  {L : Level K N R δ} {L' : Level K N R δ'} {L'' : Level K N R δ''} {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N} {k : Ker K N R δ δ'} {η : AdelicCochain K N R δ'}
  {ρ : Representation R L.U (δ → R)} {ρ' : Representation R L'.U (δ' → R)} {n : ℕ}

theorem exists_cap_eq (f : Chain K N) (s : List (GL (Fin N) K)) :
    ∃ (n : ℕ) (m : Fin n → ℤ) (s' : Fin n → List (GL (Fin N) K)) (t : Fin n → List (GL (Fin N) K × GL (Fin N) K)) (a' : Fin n → FiniteAdelicGeneralLinear₂ K N),
      (∀ i, (s' i).length = s.length) ∧ ∀ (R δ δ' : Type) [CommRing R] [Fintype δ'] (k : Ker K N R δ δ') η a,
        cap f k η s a = ∑ i, m i • (η (s' i) (a' i) ᵥ* k (t i) a (a' i)) := by
  choose J _ m t ne h using fun x : f.support => exists_ez_eq_sum_zsmul s (x.1.1.drop (s.length - 1))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ x, J x)
  replace e := e.symm
  refine ⟨n, (fun i => (-1) ^ s.length * f i.1 * m _ i.2) ∘ e, fun i => (e i).1.1.1.take s.length, (fun i => t _ i.2) ∘ e, fun i => (e i).1.1.2,
    fun i => List.length_take_of_le ?_, fun R δ δ' _ _ k η a => ?_⟩
  · have := mt List.drop_eq_nil_iff.2 (ne _ (e i).2).1; omega
  refine .trans ?_ (e.sum_comp fun i => ((-1) ^ s.length * f i.1 * m _ i.2) • (η (i.1.1.1.take s.length) i.1.1.2 ᵥ* k (t _ i.2) a i.1.1.2)).symm
  rw [cap, integ, Finsupp.sum, ← Finset.sum_coe_sort, Fintype.sum_sigma]
  simp only [h, Finset.sum_apply, Pi.smul_apply, vecMul_sum, vecMul_smul, Finset.smul_sum, mul_smul]

variable (hρ : ∀ u x, ρ u⁻¹ x = x ᵥ* L.σ u) (hρ' : ∀ u x, ρ' u⁻¹ x = x ᵥ* L'.σ u)
include hρ

include hρ'

end ArtinSoluble.L.Op.Slant
