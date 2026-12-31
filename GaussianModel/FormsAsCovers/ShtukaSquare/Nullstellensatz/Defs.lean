import GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.TriangularRank
import GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms
open Grand.Variety (ev od)
open scoped Pointwise

section
variable {R : Type} [OpField R]

def square : R →* R where
  toFun a := ev a * od a
  map_one' := by simp
  map_mul' a b := by simpa only [map_mul] using (Grand.Variety.commute_evenEmbedding_oddEmbedding b a).mul_mul_mul_comm (ev a) (od b)

def double (F : Set R) : Set R := ev '' F ∪ od '' F

theorem exists_glue {ι : Type} [Countable ι] (J J' : ι → Site ↪ Site) (d : Pairwise fun i j => Disjoint (Set.range (J i)) (.range (J j)))
    (d' : Pairwise fun i j => Disjoint (Set.range (J' i)) (.range (J' j))) {F : Set R} (c : F.Countable) :
    ∃ g : 𝔖, ∀ i, ∀ f ∈ F, g • move (J i) f = move (J' i) f := by
  have := c.to_subtype
  let x (f : F) : R := f
  choose g e using fun i => exists_move_eq (J i) x
  choose g' e' using fun i => exists_move_eq (J' i) x
  have lies (J : Site ↪ Site) : Lies (.range J) (move J x) := (lies_move J (Nominal.lies x)).mono (Set.image_subset_range ..)
  have eq (i) : (g' i * (g i)⁻¹) • move (J i) x = move (J' i) x := by simp [e, e', mul_smul]
  obtain ⟨k, h⟩ := Separate.exists_glue (x := fun i => move (J i) x) (g := fun i => g' i * (g i)⁻¹) ⟨_, d, fun _ => lies _⟩ ⟨_, d', fun i => by simpa only [eq] using lies _⟩
  have at' (J : Site ↪ Site) (f : F) : move J x f = move J f.1 := map_move J (fun x : F → R => x f) (fun _ _ => rfl) x
  exact ⟨k, fun i f m => by simpa only [Pi.smul_apply, at'] using congrFun ((h i).trans (eq i)) ⟨f, m⟩⟩

end

variable {R : Type} [Sections R]

def multiples (F : Set R) (t : ℝ) : AddSubgroup R := .closure (F * sec R t)

structure Charts {ι : Type} (x : ι → R) (m : ℕ) : Prop where
  copy (g : 𝔖) {t : ℝ} {s : R} : s ∈ sec R t → g • s ∈ sec R t
  mem (j) : x j ∈ sec R 1
  scalar (g : 𝔖) (j) : g • x j = x j
  null {F : Set R} {a : R} {w e : ℚ} {T : ℕ} : 0 ≤ w → 0 ≤ e → F.Finite → F ⊆ sec R w → a ∈ sec R (w + e) → (∀ j, a * x j ^ T ∈ multiples F (e + T)) →
    square^[m] a ∈ multiples (double^[m] F) (2 ^ m * (w + e) - w)

end FormsAsCovers.Blur
