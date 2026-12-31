import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PairingSemilocalRing
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open NumberField Filter Topology Set
open scoped Matrix
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover.Pair
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {Z U : Set (n → Af k)} {hZ : X.IsFin Z} {f : (n → Af k) → ℂ_[p]} {x y : n → Af k} {ε : ℝ} {L : Submodule ℤ (n × X.Φ → ℂ)}
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾} {c : Chart X.ι L} {av : c.ring →+* A hZ}
  {F : A hZ} {a b : Fin (dim k n) → A hZ} {ν : A hZ → (Fin (dim k n) → A hZ) → ℂ_[p]}

theorem zero_add' {P : Set (Pl k)} (h : x ∈ zeroAt P) (h' : y ∈ zeroAt P) : x + y ∈ zeroAt P :=
  fun i w hw => (congrArg₂ (· + ·) (h i w hw) (h' i w hw)).trans (add_zero _)

theorem lim_tr {P} (hy : y ∈ zeroAt P) (h : X.IsLimit (U ∩ zeroAt P) f) : X.IsLimit ((· + y) ⁻¹' U ∩ zeroAt P) fun x => f (y + x) := by
  simp only [add_comm y]; exact TowerCechCohomology.lim_mono (h.translate y) fun x hx => ⟨hx.1, zero_add' hx.2 hy⟩

variable (X y ε f) in
def Loc : Prop := ∃ U, X.IsTube U ∧ y ∈ U ∩ zeroAt X.conn ∧ ∃ V, U ∩ zeroAt X.conn ⊆ V ∧ X.IsLimit V f ∧ ∀ x ∈ V, ‖f x‖ ≤ ε

theorem Loc.germ : Loc X f y ε → Germ X fun x => f (y + x) := fun ⟨_, h, hy, _, le, l, _⟩ =>
  ⟨_, h.translate y, by simpa using hy.1, lim_tr hy.2 (TowerCechCohomology.lim_mono l le)⟩
theorem Loc.bound (l : Loc X f y ε) (h : IsUnif X Y ev) : ∀ z, ‖ev n (fun x => f (y + x)) z‖ ≤ ε := by
  have ⟨U, hU, hy, V, le, _, b⟩ := l
  exact h.bound l.germ (hU.translate y) (by simpa using hy.1) fun x hx => add_comm x y ▸ b _ (le ⟨hx.1, zero_add' hx.2 hy.2⟩)
theorem IsEventuallyNormLE.loc (s : IsEventuallyNormLE ε F) (hy : y ∈ Z ∩ zeroAt X.conn) : Loc X F.1 y ε :=
  let ⟨U, h, le, l, b⟩ := pick ((ev_lim F).and (Eventually.smallSets s)); ⟨U, h, ⟨le hy.1, hy.2⟩, _, TowerCechCohomology.etale_subset, l.1, b⟩

theorem exists_hom (h : IsUnif X Y ev) {R : Type} [CommRing R] (θ : R →+* A hZ) (l : ∀ g, Loc X (θ g).1 y 1) :
    ∃ φ : R →+* (𝔾.ProductDisc n).int, ∀ g, (φ g).1 = ev n fun x => (θ g).1 (y + x) := by
  obtain ⟨φ, e⟩ : ∃ φ : R → (𝔾.ProductDisc n).int, ∀ g, (φ g).1 = ev n fun x => (θ g).1 (y + x) :=
    ⟨fun g => ⟨_, Disc.mem_int.2 ⟨h.mem (l g).germ, (l g).bound h⟩⟩, fun _ => rfl⟩
  have one : φ 1 = 1 := Subtype.ext (by rw [e, map_one]; exact h.const 1)
  have mul g g' : φ (g * g') = φ g * φ g' := Subtype.ext (by rw [Subring.coe_mul, e, e, e, map_mul]; exact h.mul (l g).germ (l g').germ)
  have add g g' : φ (g + g') = φ g + φ g' := Subtype.ext (by rw [Subring.coe_add, e, e, e, map_add]; exact h.add (l g).germ (l g').germ)
  exact ⟨.mk' ⟨⟨φ, one⟩, mul⟩ add, e⟩

theorem ev_zero (h : IsUnif X Y ev) (g : Germ X f) : ev n f 0 = f 0 := by
  simpa [h.const, ← Pi.zero_def] using (h.comap g (0 : Matrix n n k) 0).symm

abbrev pt {z} (hz : z ∈ c.tube) : Ideal c.ring := Model.idealAt ⟨z, c.tube_subset_gen hz⟩ hz
theorem notMem_pt {z} (hz : z ∈ c.tube) {g} : g ∉ pt hz ↔ ‖X.ι (g.1 ⟨z, c.tube_subset_gen hz⟩)‖ = 1 := by
  rw [Model.mem_idealAt, not_lt]; exact ⟨le_antisymm (Model.ring_le g _ hz), Eq.ge⟩

theorem Ch.isTube (C : Ch c av) : X.IsTube (X.tube c) := ⟨L, C.tors, c, rfl⟩

theorem Ch.at (C : Ch c av) (h : IsUnif X Y ev) {z} (hz : emb X.Φ z ∈ c.tube) : ∃ φ : c.ring →+* (𝔾.ProductDisc n).int,
    (∀ g, (φ g).1 = ev n fun x => (av g).1 (et X (X.co z) + x)) ∧ (∀ g, IsUnit (φ g) ↔ g ∉ pt hz) ∧
      ∀ g, ‖(av g).1 (et X (X.co z))‖ = 1 ↔ g ∉ pt hz := by
  have M := CMTypeData.co_mem_tube C.tors c
  have hy := et_tube C.isTube ((M z).2 hz)
  obtain ⟨φ, e⟩ := exists_hom h av fun g => ⟨_, C.isTube, hy, _, inter_subset_left, C.lim g,
    TowerCechCohomology.of_rat X C.isTube.isClopen.2 (C.lim g).continuousOn.norm (isClosed_Iic (a := 1)) fun x hx => by
      rw [C.val g x ((M x).1 hx)]; exact Model.ring_le g _ ((M x).1 hx)⟩
  have T g y : X.IsLimit ((· + y) ⁻¹' X.tube c) fun x => (av g).1 (y + x) := by simpa only [add_comm y] using (C.lim g).translate y
  have key g x (hx : x ∈ X.tube c) (k : x - et X (X.co z) ∈ zeroAt X.connᶜ) : IsUnit (φ g) ↔ ‖(av g).1 x‖ = 1 := by
    rw [Disc.isUnit_iff _ (pts X Y ⟨_, k⟩ + 0), e, ← h.shift (C.isTube.translate _) (by simpa using hy.1) (T g _)]
    simp only [← add_assoc, add_sub_cancel]
    rw [ev_zero h ⟨_, C.isTube.translate x, by simpa, TowerCechCohomology.lim_mono (T g x) inter_subset_left⟩, add_zero]
  have u g : IsUnit (φ g) ↔ g ∉ pt hz := by rw [key g _ ((M z).2 hz) (sub_conn.2 (et_eq et_mem).symm), C.val g z hz, notMem_pt]
  exact ⟨φ, e, u, fun g => (key g _ hy.1 (sub_conn.2 rfl)).symm.trans (u g)⟩

theorem isMaximal_of_finite {O B : Type} [CommRing O] [CommRing B] [Algebra O B] [Algebra.FiniteType O B] (M : Ideal O)
    [M.IsMaximal] (Q : Ideal B) [hQ : Q.IsPrime] (le : M ≤ Q.comap (algebraMap O B)) (h : {P | Q ≤ P ∧ P.IsMaximal}.Finite) : Q.IsMaximal := by
  have : IsJacobsonRing (O ⧸ M) := let := Ideal.Quotient.field M; inferInstance
  let := Ideal.Quotient.algebraQuotientOfLEComap le
  have : IsScalarTower O (O ⧸ M) (B ⧸ Q) := .of_algebraMap_eq' rfl
  have := Algebra.FiniteType.of_restrictScalars_finiteType O (O ⧸ M) (B ⧸ Q)
  have J : IsJacobsonRing (B ⧸ Q) := isJacobsonRing_of_finiteType (A := O ⧸ M)
  have := Ideal.jacobson_eq_iff_jacobson_quotient_eq_bot.2 (J.out Ideal.isRadical_bot)
  obtain ⟨P, m, l⟩ := (hQ.inf_le' (s := h.toFinset) (f := id)).1 (by rw [Finset.inf_id_eq_sInf, h.coe_toFinset]; exact this.le)
  rw [h.mem_toFinset] at m
  exact le_antisymm m.1 l ▸ m.2

theorem Ch.primes (C : Ch c av) (h : IsUnif X Y ev) {g : Fin (dim k n) → c.ring} {r : complexPadicIntegers X.ι} (r0 : r ≠ 0) (h1 : ε < 1)
    (P : ∀ x ∈ X.core (X.tube c), x ∉ Z → ∃ i, ‖(a i).1 x‖ = 1) (e : ∀ i, ∀ x ∈ X.core (X.tube c), ‖(a i).1 x - (av (g i)).1 x‖ ≤ ε)
    (Q : Ideal c.ring) (hQ : Q.IsPrime) (le : GeneratedIdeal (algebraMap _ _ r) g ≤ Q) :
    Q.IsMaximal ∧ ∃ (z : _) (hz : emb X.Φ z ∈ c.tube), X.co z ∈ Z ∧ Q = pt hz := by
  have M := CMTypeData.co_mem_tube C.tors c
  have gd := Model.isGood X C.tors
  have sm (d : complexPadicIntegers X.ι) (k : ‖X.ι d‖ < 1) : algebraMap _ _ d ∈ Q := hQ.isRadical (const_rad r0 (le rho_mem) k)
  have key (R) (l : Q ≤ R) (_ : R.IsMaximal) : ∃ (z : _) (hz : emb X.Φ z ∈ c.tube), X.co z ∈ Z ∧ R = pt hz := by
    obtain ⟨⟨z, _⟩, hz, k⟩ := gd.points c R (l (by simpa using sm p Model.norm_p))
    obtain ⟨z, rfl⟩ : z ∈ X.M n := C.tors ▸ hz.1
    obtain rfl : R = pt hz := Ideal.ext fun g => (k g).trans Model.mem_idealAt.symm
    refine ⟨z, hz, (et_fin hZ).1 (by_contra fun ne => ?_), rfl⟩
    have hy := TowerCechCohomology.etale_subset (et_tube C.isTube ((M z).2 hz))
    obtain ⟨i, hi⟩ := P _ hy ne
    obtain ⟨_, -, -, u⟩ := C.at h hz
    exact (u _).1 ((norm_eq_one_of_norm_sub_lt_one ((e i _ hy).trans_lt h1)).1 hi) (l (le (gen_mem g i)))
  suffices Q.IsMaximal from ⟨this, key Q le_rfl this⟩
  have := gd.finiteType c
  refine isMaximal_of_finite (IsLocalRing.maximalIdeal (complexPadicIntegers X.ι)) Q (fun d k => sm d (Model.mem_max.1 k)) ?_
  obtain ⟨B, l⟩ := C.lev
  obtain ⟨s, hs⟩ := (compact_et hZ).elim_finite_subcover (fun y : n → Af k => (· - y) ⁻¹' (B : Set (n → Af k)))
    (fun y => l.isOpen.preimage (continuous_sub_right y)) fun y _ => mem_iUnion.2 ⟨y, by simp⟩
  refine (s.finite_toSet.biUnion (t := fun y => {R | ∃ (z : _) (hz : emb X.Φ z ∈ c.tube), et X (X.co z) - y ∈ B ∧ R = pt hz})
    fun y _ => Set.Subsingleton.finite ?_).subset fun R m => ?_
  · rintro _ ⟨z, hz, m, rfl⟩ _ ⟨z', hz', m', rfl⟩
    have := (l.conn (z - z')).2 ⟨_, B.sub_mem m m', sub_conn.2 (by
      rw [sub_sub_sub_cancel_right, map_sub, ← show et X (X.co z - X.co z') = et X _ - et X _ from smul_sub _ _ _, et_eq et_mem])⟩
    refine Ideal.ext fun g => not_iff_not.1 ?_
    obtain ⟨G, hG, rfl⟩ := Model.exists_eq_chartElement g
    rw [notMem_pt, notMem_pt]
    exact norm_eq_one_of_norm_sub_lt_one (by rw [← map_sub]; exact (this.congr X l.level c hz').2 G hG)
  · obtain ⟨z, hz, m, e⟩ := key R m.1 m.2
    obtain ⟨y, hy, m⟩ := mem_iUnion₂.1 (hs ⟨(et_fin hZ).2 m, et_mem⟩)
    exact mem_iUnion₂.2 ⟨y, hy, z, hz, m, e⟩

theorem Ch.sm (C : Ch c av) {r : complexPadicIntegers X.ι} (h : ‖X.ι r‖ ≤ ε) : IsEventuallyNormLE ε (av (algebraMap _ _ r)) := .of_forall fun _ => by rwa [C.const]

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
