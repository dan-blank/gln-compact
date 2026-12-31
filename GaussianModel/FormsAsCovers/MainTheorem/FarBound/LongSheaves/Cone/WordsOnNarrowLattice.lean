import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.FrameScalarExtension
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.WordEstimatesWithRates
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.SimpleFamilies

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Words
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Near.Lift (fixed_of_central)
open _root_.FormsAsCovers.Summit.Far.Line (IsWord Sends)
open scoped Pointwise ENNReal NNReal

variable {K Φ Φ' 𝔽 V R N : Type} [OpField K] [OpField Φ] [OpField Φ'] [OpField 𝔽] [Consts K Φ] [Consts K Φ'] [Fintype V] {Λ : Degrees K Φ} {Λ' : Degrees K Φ'}
  {A B : Subring Φ} {Q S : Set Site} (b : Blocks Q) (ι : Φ →ₒ Φ') {n : ℕ} {𝓒 : Set Φ}

def copies (A : Subring Φ) (m : ℕ) : Subring Φ := A.map (moveHom (Letters.onOdd b m))

def rings (A : Subring Φ) : Option (Finset ℕ) → Subring Φ | none => A | some s => s.sup (copies b A)

theorem rings_mono (l : A ≤ B) : ∀ o, rings b A o ≤ rings b B o
  | none => l
  | some _ => Finset.sup_mono_fun fun _ _ => image_mono l

theorem map_rings (A : Subring Φ) : ∀ o, (rings b A o).map ι.toRingHom = rings b (A.map ι.toRingHom) o
  | none => rfl
  | some s => (Finset.apply_sup_eq_sup_comp _ (Subring.map_sup · · _) (Subring.map_bot _)).trans <| Finset.sup_congr rfl fun _ _ => by
    simp only [Function.comp, copies, Subring.map_map]; exact congrArg (A.map ·) (RingHom.ext (map_move _ ι (map_smul ι)))

theorem move_central {x : Φ} (c : x ∈ Submonoid.center Φ) (J) : move J x = x := (exists_move_eq J x).elim fun γ e => e.trans (fixed_of_central c γ)

theorem rings_le_sup (l : B ≤ A ⊔ .closure 𝓒) (c : 𝓒 ⊆ Submonoid.center Φ) : ∀ o, rings b B o ≤ rings b A o ⊔ .closure 𝓒
  | none => l
  | some s => Finset.sup_le fun m i => Subring.map_le_iff_le_comap.2 <| l.trans <| sup_le
    (fun x k => le_sup_left (α := Subring Φ) (s.le_sup (f := copies b A) i ⟨x, k, rfl⟩))
    (Subring.closure_le.2 fun x k => mem_of_eq_of_mem (s := (rings b A (some s) ⊔ .closure 𝓒 : Subring Φ)) (move_central (c k) _) (le_sup_right (α := Subring Φ) (Subring.subset_closure k)))

theorem word_map [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (φ : Φ' →+* Module.End R N) (A : Subring Φ) (Z) :
    word G φ (A.map ι.toRingHom) Z = word G (φ.comp ι.toRingHom) A Z := by rw [word, word, times, Subring.coe_map, iSup_image]; rfl

variable [Serves K Φ]

abbrev bare (h : Λ.IsRing S A) (const : ∀ a : K, ev (emb K Φ a) ∈ A) (J fix keeps aside subset) :=
  (⟨S, A, h, const, nofun, nofun, J, fix, keeps, aside, subset, nofun, nofun, nofun⟩ : Letters Empty Empty Empty Λ Q).setup (B := Empty) Empty b fun _ => none

theorem exists_sites (h : Λ.IsRing S A) (const : ∀ a : K, ev (emb K Φ a) ∈ A) :
    ∃ T : ℕ → Set Site, Pairwise (Function.onFun Disjoint T) ∧ ∀ s : Finset ℕ, Λ.IsRing (s.sup T) (rings b A s) :=
  let σ := bare (Q := ∅) { b with off := fun _ _ => id } h const (.refl _) (fun _ _ => rfl) (mapsTo_id _) (empty_disjoint _) (empty_subset _)
  ⟨σ.S, fun _ _ n => (σ.apart n).mono (σ.own _) (σ.own _), σ.rings⟩

variable (n) in
structure IsNarrow (Λ : Degrees K Φ) (A : Subring Φ) (L : Set Φ) (m η : ℝ≥0) (P : Lat Λ') : Prop where
  const (a : K) : ι (emb K Φ a) = emb K Φ' a
  covers (c : ℕ) : ∃ (d : ℕ) (s : Φ'ˣ), ∀ x ∈ Λ.sec c, s * ι x ∈ Λ'.sec d
  size : length P.V (P.row 0) ⊥ ≤ m
  narrow : ∃ (c : ℕ) (s : Φ'ˣ), (∀ a, Commute a s.1) ∧ (∀ x ∈ L, s * ι x ∈ Λ'.sec c) ∧ length P.V (P.row c) (P.row 0) ≤ η
  pure : ∀ o ∈ (Finset.range n).powerset.insertNone, length P.V (P.hi ⊓ P.span ((rings b A o).map ι.toRingHom) P.lo) P.lo ≤ η

variable {sec sec' : V → V → AddSubgroup 𝔽} {F : Λ.Frame sec} {ht : V → ℕ} {W W' : Widths Φ} {P : Lat Λ'} {m η : ℝ≥0} {k c : ℕ}

variable (F n m η c) in
def Bounds : Prop := ∃ e ≤ (1 : ℝ≥0), e * m ≤ η ∧ ∀ o ∈ (Finset.range n).powerset.insertNone,
  ∀ ⦃R N : Type⦄ [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (φ : Φ →+* Module.End R N) (Z), G (times φ (rings b F.ring o) Z) ⊥ ≤ (1 + e) * G (times φ (Λ.sec c) Z) ⊥

variable {b ι} (lies : ∀ v, Lies F.S (F.act v v 1)) (bounded : W.Bounded Λ) (top : ∀ v, ht v ≤ k) (bounds : Bounds b n F m η c)
  (h : IsNarrow b ι n Λ F.ring (Λ.sec c * W.of ((n + 1) * k)) m η P)

variable (𝓒) in
structure IsGood (G : Λ.Frame sec') (s 𝓓 : Set Φ) (m η : ℝ) {𝒱} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] (φ : Φ →+* Module.End 𝒱.R N) (U : Pair N 𝒱) : Prop where
  word : IsWord G φ U
  generic : ∀ x ∈ s, Line.IsGeneric φ U m η x
  sends : ∀ x ∈ 𝓒, Sends U U (φ x)
  kills : ∀ x ∈ 𝓓, U.hi ≤ U.lo.comap (φ x)

variable {Arr I E J Γ : Type} {G : Λ.Frame sec'} {L : Letters Arr I E Λ' Q} {s 𝓓 : Set Φ}

variable (ι F ht W 𝓒 𝓓 G L P) in
structure IsWide : Prop where
  sites : L.S = F.S
  eq : L.ring = G.ring.map ι.toRingHom
  le : ring F ht W ≤ G.ring
  ge : G.ring ≤ ring F ht W ⊔ .closure 𝓒
  mem : ∀ x ∈ 𝓒, x ∈ Submonoid.center Φ ∧ ∃ c, ι x ∈ Λ'.sec c
  dead : ∀ x ∈ 𝓓, x ∈ Submonoid.center Φ ∧ P.hi ≤ P.lo.comap (P.φ (ι x))

omit [Consts K Φ] [Serves K Φ] in
variable (ι) in
theorem central_map {x} (c : x ∈ Submonoid.center Φ) : ι x ∈ Submonoid.center Φ' := Submonoid.mem_center_iff.2 fun y =>
  ((Lies.of_fixed (S := ∅) fun g => by rw [← map_smul, fixed_of_central c]).apart (Nominal.lies y) (empty_disjoint _)).commute.symm

variable [Serves K Φ'] (wide : IsWide ι 𝓒 F ht W P G L 𝓓) (sub : s ⊆ ring F ht W)
include lies bounded top bounds h wide sub

end FormsAsCovers.Summit.Far.Wide
