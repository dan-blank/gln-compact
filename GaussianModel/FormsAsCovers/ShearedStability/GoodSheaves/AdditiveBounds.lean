import GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Abelian.Refinements

noncomputable section
namespace FormsAsCovers.Shear.Good
open CategoryTheory Limits RamanujanBound ZeroObject

variable {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] {δ : C → ℝ} {A B X Y Z : C} {b c s m : ℝ}

def Floor (δ : C → ℝ) (b : ℝ) (X : C) : Prop := ∀ ⦃A⦄ (i : A ⟶ X), Mono i → -b ≤ δ A

def Ceil (δ : C → ℝ) (c : ℝ) (X : C) : Prop := ∀ ⦃B⦄ (p : X ⟶ B), Epi p → δ B ≤ c

def Short (X Y Z : C) : Prop := ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact

theorem exact_of_lift {S : ShortComplex C} (h : ∀ {T} (t : T ⟶ S.X₂), t ≫ S.g = 0 → ∃ l, l ≫ S.f = t) : S.Exact :=
  S.exact_iff_exact_up_to_refinements.2 fun T t z => have ⟨l, e⟩ := h t z; ⟨T, 𝟙 _, inferInstance, l, by simp [e]⟩

theorem Short.map (Φ : C ⥤ C') [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] :
    Short X Y Z → Short (Φ.obj X) (Φ.obj Y) (Φ.obj Z) := fun ⟨_, _, _, h⟩ => ⟨_, _, _, h.map_of_exact Φ⟩

theorem Short.add (add : IsAdditive δ) : Short X Y Z → δ Y = δ X + δ Z := fun ⟨_, _, _, h⟩ => add _ h
theorem Short.of_mono (f : X ⟶ Y) [Mono f] : Short X Y (cokernel f) := ⟨_, _, _, shortExact_cokernel f⟩
theorem Short.biprod (X Z : C) : Short X (X ⊞ Z) Z := ⟨_, _, _, (ShortComplex.Splitting.ofHasBinaryBiproduct X Z).shortExact⟩

theorem Floor.mono (h : Floor δ b X) (l : b ≤ c := by linarith) : Floor δ c X := fun _ i m => by linarith [h i m]
theorem Ceil.mono (h : Ceil δ b X) (l : b ≤ c := by linarith) : Ceil δ c X := fun _ p e => (h p e).trans l
theorem Floor.sub (h : Floor δ b Y) (f : X ⟶ Y) [Mono f] : Floor δ b X := fun _ i _ => h (i ≫ f) inferInstance
theorem Ceil.quot (h : Ceil δ b X) (f : X ⟶ Y) [Epi f] : Ceil δ b Y := fun _ p _ => h (f ≫ p) inferInstance

theorem Floor.ceil (h : Floor δ b X) (add : IsAdditive δ) : Ceil δ (b + δ X) X :=
  fun _ p _ => by linarith [h (kernel.ι p) inferInstance, add.of_epi p]

theorem Ceil.floor (h : Ceil δ c X) (add : IsAdditive δ) : Floor δ (c - δ X) X :=
  fun _ i _ => by linarith [h (cokernel.π i) inferInstance, add.of_mono i]

theorem Floor.zero (add : IsAdditive δ) (h : IsZero X) : Floor δ 0 X := fun _ i _ => by rw [add.of_isZero (h.of_mono i), neg_zero]

theorem Floor.ext (add : IsAdditive δ) (t : Short X Y Z) (h : Floor δ b X) (k : Floor δ c Z) : Floor δ (b + c) Y := fun A i _ => by
  obtain ⟨f, g, w, t⟩ := t
  have := t.mono_f
  obtain ⟨l, e⟩ := t.exact.lift' (kernel.ι (i ≫ g) ≫ i) (by simp)
  linarith [h l (mono_of_mono_fac e), k (image.ι (i ≫ g)) inferInstance, add.kernel (i ≫ g)]

theorem Ceil.ext (add : IsAdditive δ) (t : Short X Y Z) (h : Ceil δ b X) (k : Ceil δ c Z) : Ceil δ (b + c) Y :=
  (((h.floor add).ext add t (k.floor add)).ceil add).mono (by linarith [t.add add])

theorem Floor.exists_best (add : IsAdditive δ) (h : Floor δ b X) (p : 0 < s) : ∃ (A : C) (i : A ⟶ X), Mono i ∧ Ceil δ s A ∧ Floor δ s (cokernel i) := by
  let S := {x | ∃ (A : C) (i : A ⟶ X), Mono i ∧ -δ A = x}
  obtain ⟨_, ⟨A, i, m, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, X, 𝟙 X, inferInstance, rfl⟩ (sub_lt_self (sSup S) p)
  have k : Floor δ (sSup S) X := fun A i m => neg_le.1 (le_csSup ⟨b, fun _ ⟨_, i, m, e⟩ => e ▸ neg_le.1 (h i m)⟩ ⟨A, i, m, rfl⟩)
  exact ⟨A, i, m, ((k.sub i).ceil add).mono,
    (((k.ceil add).quot (cokernel.π i)).floor add).mono (by linarith [add.of_mono i])⟩

variable [SemiLength C]

def tilt (δ : C → ℝ) (s : ℝ) (X : C) : ℝ := δ X - s * len X

theorem _root_.RamanujanBound.IsAdditive.tilt (add : IsAdditive δ) (s : ℝ) : IsAdditive (tilt δ s) := fun S h => by
  simp only [Good.tilt, add S h, len_add S h]; ring

@[simp] theorem tilt_zero : tilt δ 0 = δ := funext fun _ => by simp [tilt]
@[simp] theorem tilt_tilt (s t : ℝ) : tilt (tilt δ s) t = tilt δ (s + t) := funext fun _ => by simp only [tilt]; ring

theorem rank_ghost {f : X ⟶ Y} {g : Y ⟶ Z} (h : ∀ {T} (t : T ⟶ Y), t ≫ g = 0 → ∃ l, l ≫ f = t) (u : A ⟶ Y) (v : Y ⟶ B) :
    RamanujanBound.rank (u ≫ v) ≤ RamanujanBound.rank (u ≫ g) + RamanujanBound.rank (f ≫ v) := by
  obtain ⟨l, e⟩ := h (kernel.ι (u ≫ g) ≫ u) (by simp)
  have := rank_sylvester (kernel.ι (u ≫ g)) (u ≫ v)
  rw [rank_of_mono, len_kernel, ← reassoc_of% e] at this
  linarith [rank_comp_le_right l (f ≫ v)]

def copies (T : C) : ℕ → C
  | 0 => T
  | l + 1 => copies T l ⊞ copies T l

def orbit (ξ : End X) (p : X ⟶ Y) : ∀ l, X ⟶ copies Y l
  | 0 => p
  | l + 1 => biprod.lift (orbit ξ p l) (ξ ≫ orbit ξ p l)

omit [SemiLength C]

theorem comp_orbit_succ {ξ : End X} {p : X ⟶ Y} {t : A ⟶ X} {l} : t ≫ orbit ξ p (l + 1) = 0 ↔ t ≫ orbit ξ p l = 0 ∧ t ≫ ξ ≫ orbit ξ p l = 0 :=
  show t ≫ biprod.lift (orbit ξ p l) (ξ ≫ orbit ξ p l) = 0 ↔ _ by simp [biprod.ext_to_iff]

theorem Floor.copies (add : IsAdditive δ) (h : Floor δ b X) : ∀ l, Floor δ (2 ^ l * b) (copies X l)
  | 0 => h.mono
  | l + 1 => ((h.copies add l).ext add (.biprod ..) (h.copies add l)).mono (le_of_eq (by ring))

end FormsAsCovers.Shear.Good
