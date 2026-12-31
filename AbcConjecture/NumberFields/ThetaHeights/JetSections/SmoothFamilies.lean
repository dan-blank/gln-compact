module
public import AbcConjecture.NumberFields.ThetaHeights.JetSections.Jet

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

structure Datum (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] where
  base : B →+* R
  red : S →+* K
  red_algebraMap : ∀ b, red (algebraMap B S b) = algebraMap R K (base b)
  injective : Function.Injective (algebraMap R K)
  adjoin_red : Algebra.adjoin R (Set.range red) = ⊤
  lt : n < n'
  liftChart : ι → Subalgebra B S
  chart : ι → Subalgebra R K
  overlap : ι → ι → Subalgebra R K
  pole : ι → K
  origin : ι
  pole_mem : ∀ c, pole c ∈ chart c
  pole_origin : pole origin = 1
  red_mem : ∀ c, ∀ v ∈ liftChart c, red v ∈ chart c
  left_le_overlap : ∀ c c', chart c ≤ overlap c c'
  right_le_overlap : ∀ c c', chart c' ≤ overlap c c'
  exists_unit : ∀ c v, ∃ τ ∈ liftChart c, IsUnit τ ∧ τ * v ∈ liftChart c
  exists_overlap : ∀ c c', ∀ v ∈ liftChart c, ∃ τ ∈ liftChart c', τ * v ∈ liftChart c' ∧
    ∃ θ ∈ overlap c c', θ * red τ = 1
  smooth : ∀ c, Algebra.FormallySmooth B (liftChart c)
  liftField : Fin g → Derivation B S S
  field : Fin g → Derivation R K K
  field_red : ∀ a v, field a (red v) = red (liftField a v)
  field_mem : ∀ a c, ∀ z ∈ chart c, field a z ∈ chart c
  coframe : Fin g → Ω[S⁄B]
  expand : ∀ v, KaehlerDifferential.D B S v = ∑ a, liftField a v • coframe a
  dual : ∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ liftChart c ∧ v i ∈ liftChart c) ∧
    ∀ b, ∑ i, u i * liftField b (v i) = if a = b then 1 else 0
  cech : ∀ h : ι → K, (∀ c c', h c - h c' ∈ overlap c c') →
    ∃ z : K, ∀ c, pole c ^ n * (h c - z) ∈ chart c

namespace Datum

variable {g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

def sections (𝒟 : Datum g n n' ι B S R K) (m : ℕ) : Submodule R K where
  carrier := {z | ∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.chart c}
  add_mem' ha hb c := by rw [mul_add]; exact add_mem (ha c) (hb c)
  zero_mem' c := by rw [mul_zero]; exact zero_mem _
  smul_mem' r z hz c := by rw [mul_smul_comm]; exact (𝒟.chart c).smul_mem (hz c) r

def forms (𝒟 : Datum g n n' ι B S R K) : Submodule R (Fin g → K) :=
  Submodule.pi Set.univ fun _ => 𝒟.sections n'

theorem pow_mul_field_mem (𝒟 : Datum g n n' ι B S R K) (a : Fin g) (c : ι) {z : K}
    (hz : 𝒟.pole c ^ n * z ∈ 𝒟.chart c) : 𝒟.pole c ^ n' * 𝒟.field a z ∈ 𝒟.chart c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt 𝒟.lt
  have key : 𝒟.pole c ^ n' * 𝒟.field a z = 𝒟.pole c ^ j * (𝒟.pole c * 𝒟.field a (𝒟.pole c ^ n * z)
      - n * (𝒟.pole c ^ n * z) * 𝒟.field a (𝒟.pole c)) := by
    subst hj
    rcases n with _ | n <;> simp [Derivation.leibniz_pow] <;> ring
  rw [key]
  exact mul_mem (pow_mem (𝒟.pole_mem c) j) (sub_mem
    (mul_mem (𝒟.pole_mem c) (𝒟.field_mem a c _ hz))
    (mul_mem (mul_mem (natCast_mem _ n) hz) (𝒟.field_mem a c _ (𝒟.pole_mem c))))

def differential (𝒟 : Datum g n n' ι B S R K) : 𝒟.sections n →ₗ[R] 𝒟.forms where
  toFun z := ⟨fun a => 𝒟.field a z, fun a _ c => 𝒟.pow_mul_field_mem a c (z.2 c)⟩
  map_add' z w := by ext a; simp
  map_smul' r z := by ext a; simp

structure TargetMap (𝒟 : Datum g n n' ι B S R K) (𝒟' : Datum g n n' ι B' S' R' K') where
  onCoeff : R →+* R'
  onFun : K →+* K'
  matrix : Matrix (Fin g) (Fin g) R'
  onFun_algebraMap : ∀ r, onFun (algebraMap R K r) = algebraMap R' K' (onCoeff r)
  onFun_mem : ∀ c, ∀ z ∈ 𝒟.chart c, onFun z ∈ 𝒟'.chart c
  onFun_pole : ∀ c, onFun (𝒟.pole c) = 𝒟'.pole c
  field_onFun : ∀ b z, 𝒟'.field b (onFun z) = ∑ a, matrix b a • onFun (𝒟.field a z)

structure Morphism (𝒟 : Datum g n n' ι B S R K) (𝒟' : Datum g n n' ι B' S' R' K')
    extends 𝒟.TargetMap 𝒟' where
  onBase : B →+* B'
  onLift : S →+* S'
  onLift_algebraMap : ∀ b, onLift (algebraMap B S b) = algebraMap B' S' (onBase b)
  red_onLift : ∀ v, 𝒟'.red (onLift v) = onFun (𝒟.red v)
  onLift_mem : ∀ c, ∀ v ∈ 𝒟.liftChart c, onLift v ∈ 𝒟'.liftChart c

structure Grading (𝒟 : Datum g n n' ι B S R K) where
  baseDegree : ℤ → Set B
  degree : ℤ → Set S
  algebraMap_mem : ∀ d, ∀ b ∈ baseDegree d, algebraMap B S b ∈ degree d
  closure_base : AddSubgroup.closure (⋃ d, baseDegree d) = ⊤
  closure_degree : AddSubgroup.closure (⋃ d, degree d) = ⊤
  closure_chart : ∀ c, ∀ v ∈ 𝒟.liftChart c,
    v ∈ AddSubgroup.closure ((⋃ d, degree d) ∩ 𝒟.liftChart c)
  twist : ∀ (V : Type) [CommRing V] (ξ : S →+* V) (τ : Vˣ),
    ∃ ξ' : S →+* V, ∀ d, ∀ v ∈ degree d, ξ' v = (τ ^ d : Vˣ) * ξ v

variable {𝒟 : Datum g n n' ι B S R K} {𝒟' : Datum g n n' ι B' S' R' K'}

theorem TargetMap.onFun_mem_sections (φ : 𝒟.TargetMap 𝒟') {m : ℕ} {z : K}
    (hz : z ∈ 𝒟.sections m) : φ.onFun z ∈ 𝒟'.sections m := fun c => by
  rw [← φ.onFun_pole, ← map_pow, ← map_mul]; exact φ.onFun_mem c _ (hz c)

def TargetMap.push (φ : 𝒟.TargetMap 𝒟') (ω : 𝒟.forms) : 𝒟'.forms :=
  ⟨fun b => ∑ a, φ.matrix b a • φ.onFun ((ω : Fin g → K) a), fun _ _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (φ.onFun_mem_sections (ω.2 a trivial))⟩

structure Marking (𝒟 : Datum g n n' ι B S R K) (J L : Type) where
  func : J → 𝒟.sections n
  form : L → 𝒟.forms →ₗ[R] R

namespace Marking

variable {J L σ A : Type} [CommRing A] {r : ℕ} (μ : 𝒟.Marking J L)

def Split [Fintype L] : Prop := ∃ ω : L → 𝒟.forms, ∀ η, η = ∑ l, μ.form l η • ω l

def Compatible (μ' : 𝒟'.Marking J L) (φ : 𝒟.TargetMap 𝒟') (u v : R') : Prop :=
  (∀ j, φ.onFun (μ.func j) = u • (μ'.func j : K')) ∧
    ∀ l ω, φ.onCoeff (μ.form l ω) = v * μ'.form l (φ.push ω)

end Marking

end Datum

structure WeakFrame (O : Type) {B σ : Type} [CommRing O] [CommRing B] [Algebra O B] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) where
  part : σ → Derivation O B B
  part_apply : ∀ i j, part i (f j) = if i = j then W else 0
  expand : ∀ b, W • KaehlerDifferential.D O B b = ∑ i, part i b • KaehlerDifferential.D O B (f i)

end AbcNumberFields.ThetaHeights.Section
