import GaussianModel.FormsAsCovers.Boundary.LowerBound.BumpFunctions
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Function Filter Topology
variable {n k l : ℕ} (c : Chain n) {s a b ρ R S : ℝ} {φ ψ : Test (Fin n) ℝ} {i j : Fin n} {x u v : Fin n → 𝔸} {F : Fin n → 𝔸 → ℝ} {f f' g : ℝ → ℝ}

def Born (k : ℕ) (s : ℝ) : Prop := ∀ i : Fin n, i < k → ∃ t ∈ c.fwd.stab s, IsVec i t

def HasIntegerLeadingCoords (k : ℕ) (s : ℝ) : Prop := ∀ j : Fin n, k ≤ j → ∀ x ∈ c.fwd.stab s, Integral x → (∀ l > j, x l ∈ null) → ∃ m : ℤ, x j - m ∈ null

structure Standard : Prop where
  ball (s : ℝ) : IsBall c.fwd.1 s
  bar (k : Fin n) : ∃ s, Born c (k + 1) s ∧ HasIntegerLeadingCoords c k s

variable (n) in
def splitProductTest (k : ℕ) (f g : ℝ → ℝ) : Test (Fin n) ℝ := product fun i => if i < k then f else g

variable (n) in
def cube : Test (Fin n) ℝ := splitProductTest n n chi chi

def diff (i : Fin n) (φ : Test (Fin n) ℝ) : Test (Fin n) ℝ := φ - Test.translate (Pi.single i 1) φ

def slabDiff (i : Fin n) : Test (Fin n) ℝ := diff i (splitProductTest n i chi (narrow 1))

def slabWave (j : Fin n) : Test (Fin n) ℝ := realModulation j (splitProductTest n (j + 1) chi (narrow 1))

variable {c}

theorem Born.mono (h : Born c k a) (le : a ≤ b) (lk : l ≤ k := by omega) : Born c l b :=
  fun i m => (h i (m.trans_le lk)).imp fun _ => .imp_left (c.stab_mono le ·)

theorem HasIntegerLeadingCoords.mono (h : HasIntegerLeadingCoords c k b) (le : a ≤ b) (lk : k ≤ l := by omega) : HasIntegerLeadingCoords c l a := fun j m x s => h j (lk.trans m) x (c.stab_mono le s)

theorem Born.blindIndependentOfFirstFactors_green (h : Born c k a) (b) : BlindIndependentOfFirstFactors (c.fwd.green a b) k := Lower.blindIndependentOfFirstFactors_of_invariant fun i l => (h i l).imp fun _ t => ⟨t.2, t.1 a b le_rfl⟩

theorem integral_sub_translate (u) (φ : Test (Fin n) ℝ) : ∫ x, (φ - Test.translate u φ) x = 0 :=
  (integral_sub φ.integrable (Test.translate u φ).integrable).trans (sub_eq_zero.2 (integral_sub_right_eq_self φ u).symm)

theorem IsEvenBump.areEvenBumps_ite (p : IsEvenBump R f) (q : IsEvenBump S g) (k : ℕ) : AreEvenBumps fun i : Fin n => if i < k then f else g := fun i => by
  dsimp only; split_ifs; exacts [⟨_, p⟩, ⟨_, q⟩]

theorem splitProductTest_apply (p : IsEvenBump R f) (q : IsEvenBump S g) (x) : splitProductTest n k f g x = ∏ i : Fin n, lift (if i < k then f else g) (x i) := (p.areEvenBumps_ite q k).apply x

theorem tiled_lift_ite (p : Tile (lift f)) (q : IsEvenBump S g) (le : l ≤ k) : Tiled l fun i : Fin n => lift (if i < k then f else g) :=
  ⟨fun i => by split_ifs; exacts [p.nice, q.nice], fun a => by simpa [a.trans_le le]⟩

theorem cube_apply (x) : cube n x = ∏ i, lift chi (x i) := by simp [cube, splitProductTest_apply isEvenBump_chi isEvenBump_chi]

@[simp] theorem cube_zero : cube n 0 = 1 := by simp [cube_apply, lift]

theorem Born.congr {R'} (h : Born c k a) (p : IsEvenBump R f) (p' : IsEvenBump R' f') (q : IsEvenBump S g) (t : Tile (lift f)) (t' : Tile (lift f')) (iu : Integral u) (iv : Integral v)
    (e : ∀ j : Fin n, k ≤ j → v j - u j ∈ null) (b) :
    ∫ x, splitProductTest n k f g (x - u) ∂c.fwd.green a b = ∫ x, splitProductTest n k f' g (x - v) ∂c.fwd.green a b := by
  simp only [splitProductTest_apply p q, splitProductTest_apply p' q, sub_eq_neg_add]
  exact h.blindIndependentOfFirstFactors_green b ((tiled_lift_ite t q le_rfl).shift (s := -u) (neg_mem <| iu ·)) ((tiled_lift_ite t' q le_rfl).shift (s := -v) (neg_mem <| iv ·)) fun j l =>
    funext fun x => by simpa [l.not_gt] using q.nice.congr (by simpa [neg_add_eq_sub] using e j l)

def Interp (f : 𝔸 → ℝ) : Prop := ∀ m : ℤ, f m = if m = 0 then 1 else 0

theorem Interp.one {f : 𝔸 → ℝ} {x : 𝔸} (h : Interp f) (l : Level f) (m : x ∈ Lower.null) : f x = 1 := (l.congr (by simpa)).trans (h 0)

namespace Standard
variable (h : Standard c)
include h

omit h in
theorem _root_.FormsAsCovers.Boundary.Lower.translate_zero (p : IsEvenBump R f) (q : IsEvenBump S g) (l : S ≤ 1) : Test.translate (Pi.single i 1) (splitProductTest n i f g) 0 = 0 := by
  rw [Test.translate_apply, splitProductTest_apply p q]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun z => by simpa using (q.lt (x := -1) (by simpa using (lift_ne_zero.1 z).2)).trans_le l)

end Standard

variable (c) in
structure Paired (I J : Set (Fin n)) : Prop where
  born {i : Fin n} {s : ℝ} : i ∉ I → Born c i s → Born c (i + 1) s
  alive {j : Fin n} {s : ℝ} : j ∉ J → HasIntegerLeadingCoords c (j + 1) s → HasIntegerLeadingCoords c j s

end FormsAsCovers.Boundary.Lower
