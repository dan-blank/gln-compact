import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PairingExtension
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PairingLocal
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.SimpleZeroParameters
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.LevelCochains
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity
noncomputable section
open NumberField Filter Topology Set
open scoped Matrix
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover.Pair
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {Z U : Set (n → Af k)} {hZ : X.IsFin Z} {f : (n → Af k) → ℂ_[p]} {x y : n → Af k} {ε : ℝ} {L : Submodule ℤ (n × X.Φ → ℂ)}

variable (X) in
def et (x : n → Af k) : n → Af k := idem X.connᶜ • x
open Classical in
theorem et_apply (i w) : et X x i w = if w ∈ X.conn then 0 else x i w := by
  have (P : Set (Pl k)) : (idem P • x) i w = (if w ∈ P then 1 else 0) * x i w := rfl
  rw [et, this]; by_cases h : w ∈ X.conn <;> simp [h]
theorem et_mem : et X x ∈ zeroAt X.conn := fun i w h => by rw [et_apply, if_pos h]
theorem et_eq (h : x ∈ zeroAt X.conn) : et X x = x := funext fun i => DFunLike.ext _ _ fun w => by
  classical
  rw [et_apply, ite_eq_right_iff]; exact fun k => (h i w k).symm
theorem sub_conn : x - y ∈ zeroAt X.connᶜ ↔ et X x = et X y := by
  simp only [funext_iff, DFunLike.ext_iff, et_apply]
  refine forall₂_congr fun i w => ?_
  rw [show (x - y) i w = x i w - y i w from rfl, sub_eq_zero]
  by_cases h : w ∈ X.conn <;> simp [h]
theorem et_fin (hZ : X.IsFin Z) : et X x ∈ Z ↔ x ∈ Z := by
  obtain ⟨Z, -, -, rfl⟩ := hZ; simp only [mem_setOf_eq, sub_conn, et_eq et_mem]
theorem et_tube (h : X.IsTube U) (hx : x ∈ U) : et X x ∈ U ∩ zeroAt X.conn :=
  ⟨by simpa using h.add_mem hx (sub_conn.2 (et_eq (et_mem (x := x)))), et_mem⟩
theorem compact_et (hZ : X.IsFin Z) : IsCompact (Z ∩ zeroAt X.conn) := by
  obtain ⟨Z, h, -, rfl⟩ := hZ
  convert h.image (f := et X) (continuous_const_smul _) using 1
  exact Set.ext fun x => ⟨fun ⟨⟨z, hz, e⟩, h⟩ => ⟨z, hz, (sub_conn.1 e).symm.trans (et_eq h)⟩,
    fun ⟨z, hz, e⟩ => e ▸ ⟨⟨z, hz, sub_conn.2 (et_eq et_mem)⟩, et_mem⟩⟩

def nb (hZ : X.IsFin Z) : Filter (n → Af k) where
  sets := {s | X.Near Z (· ∈ s)}
  univ_sets := let ⟨U, h, le, _⟩ := CMTypeData.exists_tube (Z' := ∅) hZ ⟨∅, isCompact_empty, isOpen_empty, by simp⟩ (by simp)
    ⟨U, h, le, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨U, h, le, k⟩ s => ⟨U, h, le, fun x hx => s (k x hx)⟩
  inter_sets := fun ⟨_, h, le, k⟩ ⟨_, h', le', k'⟩ =>
    ⟨_, h.inter h', subset_inter le le', fun x hx => ⟨k x ⟨hx.1.1, hx.2⟩, k' x ⟨hx.1.2, hx.2⟩⟩⟩

theorem pick {P : Set (n → Af k) → Prop} (h : ∀ᶠ V in (nb hZ).smallSets, P V) : ∃ U, X.IsTube U ∧ Z ⊆ U ∧ P (X.core U) :=
  let ⟨_, ⟨U, h, le, s⟩, k⟩ := eventually_smallSets.1 h; ⟨U, h, le, k _ s⟩
theorem stalk_iff (hZ : X.IsFin Z) : f ∈ X.stalk ⊤ Z ↔ ∀ᶠ V in (nb hZ).smallSets, X.IsLimit V f :=
  ⟨fun ⟨U, h, le, k⟩ => eventually_smallSets.2 ⟨X.core U, ⟨U, h, le, fun _ => id⟩, fun _ => TowerCechCohomology.lim_mono k.1⟩,
    fun h => let ⟨U, h, le, k⟩ := pick h; ⟨U, h, le, k, fun _ _ => trivial⟩⟩
theorem const_stalk (hZ : X.IsFin Z) (c : ℂ_[p]) : (fun _ => c) ∈ X.stalk ⊤ Z :=
  let ⟨U, h, le, _⟩ := (nb hZ).univ_sets; ⟨U, h, le, h.const_mem trivial⟩
theorem mul_stalk (hZ : X.IsFin Z) {g} (a : f ∈ X.stalk ⊤ Z) (b : g ∈ X.stalk ⊤ Z) : f * g ∈ X.stalk ⊤ Z := by
  rw [stalk_iff hZ] at *; exact (a.and b).mono fun _ h => h.1.mul h.2

def A (hZ : X.IsFin Z) : Subring ((n → Af k) → ℂ_[p]) where
  carrier := {f | f ∈ X.stalk ⊤ Z ∧ ∀ᶠ x in nb hZ, ‖f x‖ ≤ 1}
  zero_mem' := ⟨const_stalk hZ 0, by simp⟩
  one_mem' := ⟨const_stalk hZ 1, by simp⟩
  add_mem' a b := ⟨(stalk_iff hZ).2 ((((stalk_iff hZ).1 a.1).and ((stalk_iff hZ).1 b.1)).mono fun _ h => h.1.add h.2),
    (a.2.and b.2).mono fun _ h => ultrametric_norm_add_le₈ h.1 h.2⟩
  mul_mem' a b := ⟨mul_stalk hZ a.1 b.1, (a.2.and b.2).mono fun _ h => C.Rec.Symb.mul_le h.1 h.2⟩
  neg_mem' {f} a := ⟨by rw [← neg_one_mul]; exact mul_stalk hZ (const_stalk hZ (-1)) a.1, by simpa using a.2⟩

instance : CommRing (A hZ) := (A hZ).toCommRing

theorem ev_lim (F : A hZ) : ∀ᶠ V in (nb hZ).smallSets, X.IsLimit V F.1 ∧ ∀ x ∈ V, ‖F.1 x‖ ≤ 1 :=
  ((stalk_iff hZ).1 F.2.1).and F.2.2.smallSets

def IsEventuallyNormLE (ε : ℝ) (F : A hZ) : Prop := ∀ᶠ x in nb hZ, ‖F.1 x‖ ≤ ε
def Par (a : Fin (dim k n) → A hZ) : Prop := ∀ᶠ x in nb hZ, x ∉ Z → ∃ i, ‖(a i).1 x‖ = 1

variable {F G : A hZ} {a b : Fin (dim k n) → A hZ} {ν : A hZ → (Fin (dim k n) → A hZ) → ℂ_[p]}

theorem IsEventuallyNormLE.mul (h : IsEventuallyNormLE ε F) (G : A hZ) : IsEventuallyNormLE ε (G * F) := (G.2.2.and h).mono fun _ h => C.Rec.Symb.mul_le h.1 h.2
theorem norm_eq_one_of_norm_sub_lt_one {x y : ℂ_[p]} (h : ‖x - y‖ < 1) : ‖x‖ = 1 ↔ ‖y‖ = 1 := by
  have {x y : ℂ_[p]} (h : ‖x - y‖ < 1) (e : ‖y‖ = 1) : ‖x‖ = 1 := by
    rw [← sub_add_cancel x y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.ne.trans_eq e.symm), e, max_eq_right h.le]
  exact ⟨this (by rwa [norm_sub_rev]), this h⟩

theorem Par.near (h : Par a) (h1 : ε < 1) (e : ∀ i, IsEventuallyNormLE ε (a i - b i)) : Par b ∧ Par (a * b) := by
  refine eventually_and.1 ((h.and (eventually_all.2 e)).mono fun x h => imp_and.1 fun hx => ?_)
  obtain ⟨i, hi⟩ := h.1 hx
  have : ‖(b i).1 x‖ = 1 := (norm_eq_one_of_norm_sub_lt_one ((h.2 i).trans_lt h1)).1 hi
  exact ⟨⟨i, this⟩, i, by simp [hi, this]⟩

structure Res (ν : A hZ → (Fin (dim k n) → A hZ) → ℂ_[p]) : Prop where
  add : ∀ {a}, Par a → ∀ F G, ν (F + G) a = ν F a + ν G a
  smul : ∀ {a}, Par a → ∀ {G : A hZ} {c}, G.1 = (fun _ => c) → ∀ F, ν (G * F) a = c * ν F a
  bound : ∀ {a F ε}, Par a → 0 ≤ ε → IsEventuallyNormLE ε F → ‖ν F a‖ ≤ ε
  ideal : ∀ {a}, Par a → ∀ F i, ν (F * a i) a = 0
  det : ∀ {a b} {C : Matrix _ _ (A hZ)}, Par a → Par b → C *ᵥ a = b → ∀ F, ν (F * C.det) b = ν F a
  witt : ∀ {a F}, Par a → (∀ i, (a i).1 ∈ X.stalk (Witt p) Z) → F.1 ∈ X.stalk (Witt p) Z → ν F a ∈ Witt p

theorem Res.mul (h : Res ν) (P : Par a) (Q : Par (b * a)) (F) : ν (F * ∏ i, b i) (b * a) = ν F a := by
  rw [← Matrix.det_diagonal]; exact h.det P Q (funext (Matrix.mulVec_diagonal b a)) F

def Full (a : Fin (dim k n) → A hZ) : Prop := ∀ i, ∀ y ∈ Z ∩ zeroAt X.conn, ‖(a i).1 y‖ ≠ 1

structure Ch (c : Chart X.ι L) (av : c.ring →+* A hZ) : Prop where
  tors : tors L = X.M n
  lev : ∃ B, TowerCechCohomology.Lev L B
  le : Z ⊆ X.tube c
  lim : ∀ g, X.IsLimit (X.tube c) (av g).1
  val : ∀ g x (hx : emb X.Φ x ∈ c.tube), (av g).1 (X.co x) = X.ι (g.1 ⟨_, c.tube_subset_gen hx⟩)
  const : ∀ d : complexPadicIntegers X.ι, (av (algebraMap _ _ d)).1 = fun _ => X.ι d

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
