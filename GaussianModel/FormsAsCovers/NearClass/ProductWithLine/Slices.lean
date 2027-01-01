import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs

noncomputable section

namespace FormsAsCovers.Near.Line
open Grand Grand.Variety GaussianFoundations.Laurent Finset
open Toric (lin)
open Chow (of)
variable {K E : Type} [OpField K] [AddCommGroup E] {d : ℕ} {A B A' B' : Val E → ℝ} {Q Q' : Val (E × ℚ) → ℝ} {s t : ℚ} {G : Val E} {υ c : ℝ}

@[simp] theorem pairVal_apply (φ) : pairVal G υ φ = G φ.1 + φ.2 * υ := rfl

@[simp] theorem pairVal_comp : (pairVal G υ).comp (.inl E ℚ) = G := by ext; simp

@[simp] theorem up_pairVal : up A (pairVal G υ) = A G := by simp [up]

@[simp] theorem band_pairVal_eq_max : band s t (pairVal G υ) = max (s * υ) (t * υ) := by simp [band]

@[fun_prop] theorem isPolytope_up (a : IsPolytope A) : IsPolytope (up A) := a.comp _

@[fun_prop] theorem isPolytope_line_band : IsPolytope (band (E := E) s t) := (Toric.isPolytope_lin _).sup (Toric.isPolytope_lin _)

theorem num_add_pow (Y : Numbers E d) (x y : Chow E) (n) : Y.num ((x + y) ^ n) = ∑ j ∈ range (n + 1), n.choose j * Y.num (x ^ j * y ^ (n - j)) := by
  simp only [add_pow, map_sum, ← nsmul_eq_mul', map_nsmul, ← nsmul_eq_mul]

variable [Module ℚ E]

theorem exists_pairVal (G : Val (E × ℚ)) : ∃ G' υ, pairVal G' υ = G :=
  ⟨G.comp (.inl E ℚ), G (0, 1), AddMonoidHom.ext fun φ => by rw [pairVal_apply, ← Val.map_rat]; simp [← map_add]⟩

def Level (Q : Val (E × ℚ) → ℝ) (t : ℚ) : Prop := ∀ υ : ℝ, t * υ ≤ Q (pairVal 0 υ)

def slice (Q : Val (E × ℚ) → ℝ) (t : ℚ) (G : Val E) : ℝ := ⨅ υ : ℝ, Q (pairVal G υ) - t * υ

theorem Level.slice (h : Level Q t) (q : IsPolytope Q) : IsPolytope (slice Q t) ∧ ∀ G c, c ≤ slice Q t G ↔ ∀ υ, c + t * υ ≤ Q (pairVal G υ) := by
  classical
  obtain ⟨s, le, ge⟩ := isPolytope_iff.1 q
  let I := {p ∈ s ×ˢ s | p.1.2 ≤ t ∧ t ≤ p.2.2}
  have mean p (m : p ∈ I) : ∃ a b : ℚ, (0 : ℝ) ≤ a ∧ (0 : ℝ) ≤ b ∧ (a + b : ℝ) = 1 ∧ (a * p.1.2 + b * p.2.2 : ℝ) = t :=
    mod_cast (Icc_subset_segment (𝕜 := ℚ) (mem_filter.1 m).2 : ∃ a b : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * p.1.2 + b * p.2.2 = t)
  choose! a b pa pb one eq using mean
  have ne : I.Nonempty := by
    obtain ⟨⟨φ, m, e⟩, ψ, k, f⟩ := And.intro (ge (pairVal 0 (-1))) (ge (pairVal 0 1))
    exact ⟨(φ, ψ), mem_filter.2 ⟨mk_mem_product m k, by simpa using (h _).trans e.ge, by simpa using (h _).trans f.ge⟩⟩
  let A (G : Val E) := I.sup' ne fun p => G (a p • p.1.1 + b p • p.2.1)
  have key G c : c ≤ A G ↔ ∀ υ, c + t * υ ≤ Q (pairVal G υ) := by
    simp only [A, le_sup'_iff, map_add, Val.map_rat]
    refine ⟨fun ⟨p, m, l⟩ υ => ?_, fun l => ?_⟩
    · have k := mem_product.1 (mem_filter.1 m).1
      have x := mul_le_mul_of_nonneg_left (le _ k.1 (pairVal G υ)) (pa p m)
      have y := mul_le_mul_of_nonneg_left (le _ k.2 (pairVal G υ)) (pb p m)
      rw [pairVal_apply] at x y
      linear_combination l + x + y + Q (pairVal G υ) * one p m - υ * eq p m
    by_contra! n
    have mem {φ ψ} (m : φ ∈ s) (k : ψ ∈ s) (x : φ.2 ≤ t) (y : t ≤ ψ.2) : (φ, ψ) ∈ I := mem_filter.2 ⟨mk_mem_product m k, x, y⟩
    obtain ⟨υ, x, y⟩ := Finset.exists_between' (({φ ∈ s | φ.2 < t}).image fun φ => (G φ.1 - c) / (t - φ.2))
      (({φ ∈ s | t < φ.2}).image fun φ => (c - G φ.1) / (φ.2 - t)) <| by
      simp only [forall_mem_image, mem_filter]
      rintro φ ⟨m, x⟩ ψ ⟨k, y⟩
      have i := mem m k x.le y.le
      have n := n _ i; have e := eq _ i; have o := eq_sub_of_add_eq (one _ i)
      have p : (0 : ℝ) < ψ.2 - φ.2 := by simpa using x.trans y
      rw [div_lt_div_iff₀ (by simpa) (by simpa), ← e]
      rw [o] at n ⊢
      linarith [mul_lt_mul_of_pos_left n p]
    simp only [forall_mem_image, mem_filter] at x y
    obtain ⟨φ, m, e⟩ := ge (pairVal G υ)
    replace l := (l υ).trans e.ge
    rw [pairVal_apply] at l
    obtain k | k | k := lt_trichotomy φ.2 t
    · linarith [(div_lt_iff₀ (by simpa)).1 (x ⟨m, k⟩)]
    · have i := mem m m k.le k.ge
      have := n _ i
      rw [← add_mul, one _ i] at this; rw [k] at l; linarith
    · linarith [(lt_div_iff₀ (by simpa)).1 (y ⟨m, k⟩)]
  rw [show Line.slice Q t = A from funext fun G => IsGLB.ciInf_eq (isGLB_iff_le_iff.2 fun c => by simp [key, lowerBounds, le_sub_iff_add_le])]
  exact ⟨IsPolytope.fun_finsetSup' ne fun _ _ => isPolytope_unit _, key⟩

theorem Level.le (h : Level Q t) (q : IsPolytope Q) (G υ) : Line.slice Q t G + t * υ ≤ Q (pairVal G υ) := ((h.slice q).2 G _).1 le_rfl υ

theorem vol_mono (X : Variety K E d) : Monotone X.vol := fun _ _ l => ENNReal.toReal_mono (QuaternionForms.Rk_ne_top (X.fg_Γ _) _) (QuaternionForms.Rk.mono_left (X.Γ_mono l))

end FormsAsCovers.Near.Line
