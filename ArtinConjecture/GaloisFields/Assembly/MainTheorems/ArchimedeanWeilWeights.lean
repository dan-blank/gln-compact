import Functoriality.Statements.AutomorphicForms.Parameters.Exponents
import Functoriality.Statements.ArchimedeanWeilGroups.Traces
import Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Functoriality.Statements.ArchimedeanParameters.Statement

set_option autoImplicit false
open NumberField Matrix
open scoped Classical DirectSum

noncomputable section
namespace ArtinGaloisProofs.InducedSatakeParameters

def Has {F : Type} [Field F] {τ : F →+* ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V) (P : Multiset (ℤ × ℂ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ V) (l : ι → ℤ) (u : ι → ℂ),
    (∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) a, x.1.val = z → ρ x (b a) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a) z • b a) ∧
    P = Finset.univ.val.map fun a => (l a, u a)

def cjP (P : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := P.map fun p => (-p.1, p.2)

theorem map_univ_sum {ι α : Type} [Fintype ι] (f : ι → α) :
    (Finset.univ.val.map f) = ∑ a, ({f a} : Multiset α) := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Finset.univ.val.map f), Multiset.map_map]
  rfl

variable {F : Type} [Field F] {τ : F →+* ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem has_of_wt {n : ℕ} {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b l u} (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) ρ b l u) :
    Has ρ (Finset.univ.val.map fun a => (l a, u a)) := ⟨Fin n, inferInstance, b, l, u, h.1, rfl⟩

theorem has_unique {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V} {P P' : Multiset (ℤ × ℂ)} (h : Has ρ P) (h' : Has ρ P') :
    P = P' := by
  obtain ⟨ι, fι, b, l, u, hb, rfl⟩ := h
  obtain ⟨ι', fι', b', l', u', hb', rfl⟩ := h'
  refine ArchimedeanWeilGroup.ParameterTraces.eq_of_complexTrace_eq _ _ fun x hx => ?_
  obtain ⟨z, e1, e2⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC hx
  have hv : x.val = ((z : ℂ) : Quaternion ℝ) := by rw [e1]; rfl
  have m := ArchimedeanWeilGroup.WeilGroupStructure.mem_weilGroup_of_inC τ hx
  have t : ∀ (κ : Type) [Fintype κ] (c : Module.Basis κ ℂ V) (k : κ → ℤ) (s : κ → ℂ),
      (∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) a, x.1.val = z → ρ x (c a) = ArchimedeanLanglandsParameter.complexQuasiCharacter (k a) (s a) z • c a) →
      ArchimedeanWeilGroup.trC (Finset.univ.val.map fun a => (k a, s a)) x = LinearMap.trace ℂ V (ρ ⟨x, m⟩) := by
    intro κ _ c k s hc
    rw [LinearMap.trace_eq_matrix_trace ℂ c, Matrix.trace]
    simp only [ArchimedeanWeilGroup.trC, Multiset.map_map, Function.comp_def, ← e2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hc ⟨x, m⟩ z a hv]
    simp
  rw [t _ b l u hb, t _ b' l' u' hb']

theorem has_equiv {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V}
    {σ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) U} (e : ρ.Equiv σ) {P : Multiset (ℤ × ℂ)} (h : Has ρ P) : Has σ P := by
  obtain ⟨ι, fι, b, l, u, hb, rfl⟩ := h
  refine ⟨ι, fι, b.map e.toLinearEquiv, l, u, fun x z a hx => ?_, rfl⟩
  have h1 := Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap x (b a)
  rw [hb x z a hx] at h1
  simp only [Module.Basis.map_apply, Representation.Equiv.toLinearEquiv_apply]
  rw [← h1]
  exact map_smul e.toIntertwiningMap.toLinearMap _ _

end ArtinGaloisProofs.InducedSatakeParameters
