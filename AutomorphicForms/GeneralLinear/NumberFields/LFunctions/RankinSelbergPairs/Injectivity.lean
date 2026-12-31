import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.EqualRankValueAtZero
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.WhittakerModels
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Locality

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top Locality Models
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
namespace Injective
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

def Conj (V : Type) : Type := V
instance : AddCommGroup (Conj V) := ‹AddCommGroup V›
instance : Module ℂ (Conj V) := Module.compHom V (starRingEnd ℂ)
def conjRep (π : Representation ℂ (GLv v n) V) : Representation ℂ (GLv v n) (Conj V) where
  toFun h := ⟨⟨π h, (π h).map_add⟩, fun a x => (π h).map_smul (conj a) x⟩
  map_one' := LinearMap.ext fun x => DFunLike.congr_fun π.map_one x
  map_mul' g h := LinearMap.ext fun x => DFunLike.congr_fun (π.map_mul g h) x
def conjMap {X : Type} (i : V →ₗ[ℂ] X → ℂ) : Conj V →ₗ[ℂ] X → ℂ where
  toFun x g := conj (i x g)
  map_add' x y := funext fun g => (congrArg (fun φ : X → ℂ => conj (φ g)) (i.map_add x y)).trans (map_add _ _ _)
  map_smul' a x := funext fun g => (congrArg (fun φ : X → ℂ => conj (φ g)) (i.map_smul (conj a) x)).trans (by simp)
theorem conj_smul (a : ℂ) (x : V) : @Eq V (a • x) (conj a • show Conj V from x) := by
  show _ = conj (conj a) • x
  rw [conj_conj]
theorem conjRep_irr {π : Representation ℂ (GLv v n) V} (h : π.IsIrreducible) : (conjRep π).IsIrreducible := by
  let e : Subrepresentation (conjRep π) ≃o Subrepresentation π :=
    { toFun := fun U => ⟨⟨U.1.toAddSubmonoid, fun a x m => (conj_smul a x).symm ▸ U.1.smul_mem (conj a) m⟩, U.2⟩
      invFun := fun U => ⟨⟨U.1.toAddSubmonoid, fun a x m => U.1.smul_mem (conj a) m⟩, U.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder
theorem component {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) (hf : Eigen f) : IsComponent (bar f) (conjRep π) (conjMap i) :=
  ⟨conjRep_irr c.irr, fun h x g => congrArg conj (c.comm h x g), fun x hx => bar_cl hf (c.cl x hx)⟩
theorem mem_conj (L : Place v) {π : Representation ℂ (GLv v n) V} {W} : W ∈ whittakerModel (conjRep π) L.ψ⁻¹ ↔ ∃ W' ∈ whittakerModel π L.ψ, W = fun g => conj (W' g) := by
  have e x : L.ψ⁻¹ x = conj (L.ψ x) := by rw [AddChar.inv_apply', inv_eq_conj (L.self.norm x)]
  constructor
  · rintro ⟨Λ, x, h, rfl⟩
    exact ⟨_, ⟨⟨⟨fun y => conj (Λ y), fun y z => (congrArg conj (Λ.map_add y z)).trans (map_add _ _ _)⟩, fun a y =>
      (congrArg (fun z => conj (Λ z)) (conj_smul a y)).trans ((congrArg conj (Λ.map_smul (conj a) y)).trans (by simp))⟩, x, fun u y hu => (congrArg conj (h u y hu)).trans (by rw [e, map_mul, conj_conj]; rfl), rfl⟩,
      funext fun g => (conj_conj _).symm⟩
  · rintro ⟨_, ⟨Λ, x, h, rfl⟩, rfl⟩
    exact ⟨⟨⟨fun y => conj (Λ y), fun y z => (congrArg conj (Λ.map_add y z)).trans (map_add _ _ _)⟩, fun a y => (congrArg conj (Λ.map_smul (conj a) y)).trans (by simp)⟩, x,
      fun u y hu => (congrArg conj (h u y hu)).trans (by rw [e, map_mul]; rfl), rfl⟩

variable [AdeleTopologyProperties K]
theorem equiv {f : Form K} {π : Representation ℂ (GLv v f.n) V} {π' : Representation ℂ (GLv v f.n) V'} {i} (c : IsComponent f π i) (irr : π'.IsIrreducible) (ad : IsAdmissible π')
    (l : V' → Module.Dual ℂ V) (add : ∀ a y y' x, l (a • y + y') x = conj a * l y x + l y' x) (inv : ∀ h y x, l (π' h y) (π h x) = l y x) {y₀ x₀} (ne : l y₀ x₀ ≠ 0) : Nonempty (π.Equiv π') := by
  have A := s_coeffs K (s_model K) f v V π i c
  have l0 x : l 0 x = 0 := by simpa using add 1 0 0 x
  obtain ⟨b, hb, bi⟩ := A.form
  have can h x : π h (π h⁻¹ x) = x := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have sm y : SmoothVector π.dual (l y) := Model.smooth (mem_of_superset ((ad.1 y).mem_nhds (show π' 1 y = y by simp)) fun h (hh : π' h y = y) =>
    LinearMap.ext fun x => show l y (π h⁻¹ x) = l y x by rw [← inv h, hh, can])
  choose T hT using fun y => (A.riesz _).1 (sm y)
  simp only [← hb] at hT
  have ext y y' (h : ∀ x, b.inner y x = b.inner y' x) : y = y' := sub_eq_zero.1 (b.definite _ (by
    have := b.add_left (y - y') y' (y - y')
    rw [sub_add_cancel] at this
    linear_combination h (y - y') - this))
  let L : V' →ₗ[ℂ] V := ⟨⟨T, fun y y' => ext _ _ fun x => by rw [b.add_left, ← hT, ← hT, ← hT]; simpa using add 1 y y' x⟩, fun a y => ext _ _ fun x => by
    rw [RingHom.id_apply, b.smul_left, ← hT, ← hT]; simpa [l0] using add a y 0 x⟩
  let E : π'.IntertwiningMap π := ⟨L, fun h => LinearMap.ext fun y => ext (T (π' h y)) (π h (T y)) fun x => by
    rw [← can h x, bi, ← hT, ← hT, inv]⟩
  have := c.irr
  refine ⟨(E.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero E).resolve_right fun e => ne ?_)).symm⟩
  have z : T y₀ = 0 := by
    have : E y₀ = 0 := by rw [e]; rfl
    exact this
  have := b.smul_left (0 : V) x₀ 0
  rw [hT, z]
  simpa using this

theorem whittaker {ψ} {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) {Λ} (h : Functional π ψ Λ) (x : V) :
    IsWhittaker ψ (WeightedShifting.coef π Λ x) ∧ ∀ z g, ‖WeightedShifting.coef π Λ x (g * blockScalarDiagonal f.n z)‖ = ‖WeightedShifting.coef π Λ x g‖ := by
  refine ⟨⟨h.left x, (smooth c x).imp fun t ht => ⟨ht.1, smoothOfLevel_coef ht.2⟩⟩, fun z g => ?_⟩
  by_cases x0 : x = 0
  · simp [x0, WeightedShifting.coef]
  obtain ⟨η, hη⟩ := Twists.exists_centre f
  rw [WeightedShifting.coef, map_mul, Module.End.mul_apply, show π (blockScalarDiagonal f.n z) x = cu η v z • x from Model.inj c (funext fun g => by rw [c.comm, Twists.centre hη (c.cl x x0), map_smul]; rfl),
    map_smul, map_smul, norm_smul, cu, hη.1.abs, one_mul, WeightedShifting.coef]

omit [AdeleTopologyProperties K] in
theorem lims {L : Place v} {π : Representation ℂ (GLv v n) V} {π' : Representation ℂ (GLv v n) V'} {β ε} (H : HasFactors L.μ L.ψ L.ϖ le_rfl (rankinSelbergData (whittakerModel π L.ψ) (whittakerModel (conjRep π') L.ψ⁻¹)) β ε)
    {Λ Λ'} (h : Functional π L.ψ Λ) (h' : Functional π' L.ψ Λ') {x y} (w : IsWhittaker L.ψ (WeightedShifting.coef π Λ x)) (w' : IsWhittaker L.ψ (WeightedShifting.coef π' Λ' y)) (Φ) (T : Test Φ) :
    ∃ a, Lim L β (prod (WeightedShifting.coef π Λ x) (WeightedShifting.coef π' Λ' y) Φ) a := by
  obtain ⟨F, -, r, -⟩ := H.equation ⟨_, _, Φ⟩ ⟨⟨Λ, x, h, rfl⟩, (mem_conj L).2 ⟨_, ⟨Λ', y, h', rfl⟩, rfl⟩, T⟩
  exact ⟨_, of_ratio (smoothUnipotentInvariant_prod w w' T) (by rw [← left_eq]; exact r)⟩
end Injective
open Injective

end GeneralLinearForms.Pairs
