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

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
