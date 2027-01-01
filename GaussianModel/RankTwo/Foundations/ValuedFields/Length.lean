import GaussianModel.RankTwo.Foundations.ValuedFields.Commensurability

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] {β : Type*} {A : K.Sub ι} {W X Y Z : K.Mod ι} {Y' Z' : K.Mod κ}
  {s t : ℝ}

protected theorem Within.self (w : Y ≲ Z) : Y ≲ Z := w

macro_rules | `(tactic| gcongr_discharger) => `(tactic| ((with_reducible apply Within.self); within))

attribute [simp] len_nonneg len_sup len_inf

@[simp] theorem len_self (Y : K.Mod ι) : len Y Y = 0 := by simpa using len_add le_rfl le_rfl (.refl Y)
theorem len_of_le (h : Y ≤ Z) : len Y Z = 0 := by rw [← len_sup, sup_eq_right.2 h, len_self]
theorem len_eq_zero (w : Y ≲ Z := by within) : len Y Z = 0 ↔ Y ≤ Z := ⟨fun h => le_of_len w h.le, len_of_le⟩
@[simp] theorem len_bot (Y : K.Mod ι) : len ⊥ Y = 0 := len_of_le bot_le
@[simp] theorem len_top (Y : K.Mod ι) : len Y ⊤ = 0 := len_of_le le_top
@[simp] theorem len_sup' (Y Z : K.Mod ι) : len (Z ⊔ Y) Z = len Y Z := by rw [sup_comm, len_sup]
@[simp] theorem len_inf' (Y Z : K.Mod ι) : len Y (Z ⊓ Y) = len Y Z := by rw [inf_comm, len_inf]
theorem len_congr_left (h : X ⊔ Z = Y ⊔ Z) : len X Z = len Y Z := by rw [← len_sup, h, len_sup]
theorem len_congr_right (h : X ⊓ Y = X ⊓ Z) : len X Y = len X Z := by rw [← len_inf, h, len_inf]
theorem len_sup_of_le (h : W ≤ Z) : len (Y ⊔ W) Z = len Y Z := len_congr_left (by order)
theorem len_inf_of_le (h : Y ≤ W) : len Y (Z ⊓ W) = len Y Z := len_congr_right (by order)

theorem len_sup_eq (X Y Z : K.Mod ι) (w : X ⊔ Y ≲ Z := by within) : len (X ⊔ Y) Z = len X (Y ⊔ Z) + len Y Z := by
  rw [← len_sup X, ← len_sup Y, len_add le_sup_right le_sup_right (by simpa using w), ← sup_assoc, len_sup]

theorem len_inf_eq (X Y Z : K.Mod ι) (w : X ≲ Y ⊓ Z := by within) : len X (Y ⊓ Z) = len X Y + len (X ⊓ Y) Z := by
  rw [← len_inf X Y, ← len_inf _ Z, len_add inf_le_left inf_le_left (by simpa using w), inf_assoc, len_inf]

theorem len_eq_of_le_left (h : Y ≤ X) (Z : K.Mod ι) (w : X ≲ Z := by within) : len X Z = len X (Y ⊔ Z) + len Y Z := by
  rw [← len_sup_eq X Y Z, sup_eq_left.2 h]

theorem len_eq_of_le_right (X : K.Mod ι) (h : Z ≤ Y) (w : X ≲ Z := by within) : len X Z = len X Y + len (X ⊓ Y) Z := by
  rw [← len_inf_eq X Y Z, inf_eq_right.2 h]

theorem len_mono_left (h : X ≤ Y) (Z : K.Mod ι) (w : Y ≲ Z := by within) : len X Z ≤ len Y Z := by simp [len_eq_of_le_left h Z]
theorem len_mono_right (X : K.Mod ι) (h : Z ≤ Y) (w : X ≲ Z := by within) : len X Y ≤ len X Z := by simp [len_eq_of_le_right X h]

@[gcongr] theorem len_mono (h : W ≤ Y) (h' : Z ≤ X) (w : Y ≲ Z := by within) : len W X ≤ len Y Z :=
  (len_mono_left h X).trans (len_mono_right Y h')

theorem len_inf_le (X Y Z : K.Mod ι) (w : X ≲ Y ⊓ Z := by within) : len X (Y ⊓ Z) ≤ len X Y + len X Z := by
  rw [len_inf_eq X Y Z]; linarith [len_mono_left (inf_le_left (a := X) (b := Y)) Z]

theorem len_inf_inf (W X Y Z : K.Mod ι) (w : W ≲ Y := by within) (w' : X ≲ Z := by within) : len (W ⊓ X) (Y ⊓ Z) ≤ len W Y + len X Z :=
  (len_inf_le (W ⊓ X) Y Z).trans (add_le_add (len_mono_left inf_le_left _) (len_mono_left inf_le_right _))

theorem map_within_iff {f : Mat ι κ} : Y.map f ≲ Z' ↔ Y ≲ Z'.comap f := by simp [Within, map_le_iff]

theorem len_map (f : Mat ι κ) (Y : K.Mod ι) (Z : K.Mod κ) (w : Y.map f ≲ Z := by within) : len (Y.map f) Z = len Y (Z.comap f) := by
  have l : Lin.Sub.ker f ≤ Z.comap f := Lin.Sub.comap_mono f bot_le
  rw [← len_inf Y, ← len_exact f inf_le_left (by simpa using map_within_iff.1 w), len_of_le (Y := Y ⊓ _) (by order), Lin.Sub.map_inf_comap]; simp

theorem len_map_map (f : Mat ι κ) (Y Z : K.Mod ι) (w : Y.map f ≲ Z.map f := by within) : len (Y.map f) (Z.map f) = len Y (Z ⊔ Lin.Sub.ker f) := by
  rw [len_map f Y _, Lin.Sub.comap_map]

theorem len_map_le (f : Mat ι κ) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (Y.map f) (Z.map f) ≤ len Y Z :=
  (len_map_map f Y Z).trans_le (len_mono_right _ le_sup_left)

theorem len_comap_comap (f : Mat κ ι) (Y Z : K.Mod ι) (w : Y.comap f ≲ Z.comap f := by within) :
    len (Y.comap f) (Z.comap f) = len (Lin.Sub.map f ⊤ ⊓ Y) Z := by
  rw [← len_map f _ Z (map_within_iff.2 w), ← Lin.Sub.map_inf_comap, top_inf_eq]

theorem len_comap_le (f : Mat κ ι) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (Y.comap f) (Z.comap f) ≤ len Y Z :=
  (len_comap_comap f Y Z).trans_le (len_mono_left inf_le_right _)

theorem len_relImage (R S : K.Mod (ι ⊕ κ)) (Y Z : K.Mod ι) (r : R ≲ S := by within) (w : Y ≲ Z := by within) :
    len (R.relImage Y) (S.relImage Z) ≤ len R S + len Y Z :=
  (len_map_le ..).trans <| (len_inf_inf ..).trans <| by linarith [len_comap_le (.fst : Mat (ι ⊕ κ) ι) Y Z]

theorem len_relImage_le (R : K.Mod (ι ⊕ κ)) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (R.relImage Y) (R.relImage Z) ≤ len Y Z := by
  simpa using len_relImage R R Y Z

theorem len_twist (t : ℝ) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (twist t Y) (twist t Z) = len Y Z := by
  have h t {Y Z : K.Mod ι} (w : Y ≲ Z) : len (twist t Y) (twist t Z) ≤ len Y Z := by simp only [twist_eq_relImage]; exact len_relImage_le _ Y Z
  exact (h t w).antisymm (by simpa using h (-t) (Y := twist t Y) (Z := twist t Z) (by simpa))

theorem fib_inf_ball_of_nonpos (Y : K.Mod ι) (h : t ≤ 0) : fib (Y ⊓ ball t) = fib Y := by
  rw [← fib_inf_ball, inf_assoc, ball_inf_ball, max_eq_right h, fib_inf_ball]

theorem lead_lat (A : K.Sub ι) (h : 0 ≤ t) : lead t (lat A) = red A := by rw [lead, twist_lat, fib_inf_ball_of_nonpos _ (by simpa), fib_sub]

theorem len_lat_ball (A : K.Sub ι) (h : 0 ≤ t) : len (lat A) (ball t) = t * rk A := by
  rw [len_ball (lat_le_ball A) h, intervalIntegral.integral_congr (g := fun _ => rk A) fun s m => by simp [lead_lat A (Set.uIcc_of_le h ▸ m).1]]; simp

@[simp] theorem sub_le_ball_iff : sub A ≤ ball t ↔ A = ⊥ := by
  refine ⟨fun h => ?_, by simp +contextual⟩
  have := fib.mono ((twist (1 - t)).mono h)
  rw [← rk_eq_zero, ← red.rk_eq A, rk_eq_zero]; simpa [fib_ball] using this

theorem exists_len_twist (Y : K.Mod ι) : ∃ C, sub C ≤ Y ∧ ∀ t, 0 ≤ t → len Y (twist t Y) = t * (rk (span Y) - rk C) := by
  obtain ⟨R, rfl⟩ := exists_image Y
  refine ⟨R.comap .inr, by rw [Hom.map_comap, ← relImage_bot]; gcongr; exact bot_le, fun t h => ?_⟩
  set G : K.Mod (ι ⊕ ι) := (ball 0).comap .fst ⊓ sub R
  have ex (f : Mat (ι ⊕ ι) ι) : len (G ⊓ .ker f) (twist t (G ⊓ .ker f)) + len (G.map f) (twist t (G.map f)) = len G (twist t G) := by
    simpa using len_exact f (twist_le G h) (within_twist ..)
  have n {κ : Type} [Finite κ] (A : K.Sub κ) : len (lat A) (twist t (lat A)) = t * rk A := by rw [← lat_inf_ball A h, len_inf, len_lat_ball A h]
  have a : G ⊓ .ker .fst = sub (R ⊓ .ker .fst) := by ext; simp +contextual [G, zero_mem]
  have b : G.map .fst = lat (R.map .fst) := by simp [G, lat, inf_comm _ (sub R), Lin.Sub.map_inf_comap]
  have c : G ⊓ .ker .snd = lat (R ⊓ .ker .snd) := by rw [lat, ← ball_prod]; ext; simp [G, -ball_prod]; aesop
  have e := (ex .snd).trans (ex .fst).symm
  rw [a, b, c, n, n, twist_sub, len_self] at e
  rw [Hom.map_relImage span, span_sub, span_ball, relImage_top]
  refine Eq.trans (b := len (G.map .snd) (twist t (G.map .snd))) rfl ?_
  linear_combination e + t * rk_map_fst_add R - t * rk_exact .snd R

theorem len_twist_self (Y : K.Mod ι) (h : 0 ≤ t) (w : Y ≲ ball 0 := by within) : len Y (twist t Y) = t * rk (span Y) := by
  obtain ⟨C, l, e⟩ := exists_len_twist Y
  obtain rfl : C = ⊥ := by simpa using l.trans_within w
  simp [e t h]

theorem len_ball_ball (h : s ≤ t) : len (ball s : K.Mod ι) (ball t) = (t - s) * Nat.card ι := by
  simpa using len_twist_self (ball s : K.Mod ι) (sub_nonneg.2 h)

end RankTwoForms.ValuedField
