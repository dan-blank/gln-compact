import GaussianModel.FormsAsCovers.NearClass.NormBound.PatchNorm

noncomputable section
namespace FormsAsCovers.Near
open Tests Space Sheaves Filter
open MvPolynomial (X C aeval rename)
variable {P : Type} (T : Sheaves P) (φ : P ≃ P) {c : ℝ} (pos : 0 < c) {Y : Space P} {u v z W : P → ℝ} {R a : ℝ}

def move : (P → ℝ) ≃ₗ[ℝ] P → ℝ := (LinearEquiv.funCongrLeft ℝ ℝ φ).trans (.smulOfNeZero ℝ _ c pos.ne')

theorem move_mono : Monotone (move φ pos) := fun _ _ l _ => mul_le_mul_of_nonneg_left (l _) pos.le
theorem move_nonneg (l : 0 ≤ u) : 0 ≤ move φ pos u := by simpa using move_mono φ pos l
@[simp] theorem move_inf : move φ pos (u ⊓ v) = move φ pos u ⊓ move φ pos v := funext fun _ => mul_min_of_nonneg _ _ pos.le
@[simp] theorem move_sup : move φ pos (u ⊔ v) = move φ pos u ⊔ move φ pos v := funext fun _ => mul_max_of_nonneg _ _ pos.le

abbrev movedObjects : Objects P :=
  ⟨T.Ob, T.Ext, T.mass, fun D => T.Kills (move φ pos D), fun u => T.twist (move φ pos u), fun D => T.cone (move φ pos D),
    T.Nef.comap (move φ pos).toLinearMap, (move φ pos).symm T.H, T.C⟩

variable {T φ pos}

theorem moved_div : u ∈ (movedObjects T φ pos).Div ↔ move φ pos u ∈ T.Div := by
  simp only [Objects.Div, mem_span_cone, PointedCone.mem_comap, LinearEquiv.coe_coe, map_add]
  exact ((move φ pos).surjective.exists (p := fun v => v ∈ T.Nef ∧ v + move φ pos u ∈ T.Nef)).symm

theorem moved_eff (e : (movedObjects T φ pos).Eff u) : T.Eff (move φ pos u) := ⟨moved_div.1 e.1, move_nonneg _ _ e.2⟩
theorem moved_dom : (movedObjects T φ pos).Dom R u ↔ T.Dom R (move φ pos u) := by simp [Objects.Dom]
theorem moved_liesOn : (movedObjects T φ pos).LiesOn u = T.LiesOn (move φ pos u) := by ext; simp [Objects.LiesOn]

theorem moved_built {Q M} (h : T.Built Q a M) : (movedObjects T φ pos).Built Q a M := by
  induction h with
  | zero z l => exact .zero z l
  | of q l => exact .of q l
  | ext t _ _ l x y => exact .ext t x y l

variable (T φ pos) in
abbrev moved : Sheaves P where
  T := movedObjects T φ pos
  one_le := T.one_le
  nef := by simpa using T.nef
  absorbs h := by simpa using T.absorbs h
  rotate t := (T.rotate t).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩
  mass_nonneg := T.mass_nonneg
  mass_ext := T.mass_ext
  ext_zero := T.ext_zero
  kills_zero := by simpa using @T.kills_zero
  kills_mono k l := T.kills_mono k fun _ q => mul_le_mul_of_nonneg_left (l _ (pos_of_mul_pos_right q pos.le)) pos.le
  kills_ext t p q k l := by simpa using T.kills_ext t (move_nonneg φ pos p) (move_nonneg φ pos q) k l
  kills_inf e f d k l := by simpa using T.kills_inf (moved_eff e) (moved_eff f) (by simpa using moved_div.1 d) k l
  twist_zero := by simpa using T.twist_zero
  twist_add d e := by simpa using T.twist_add (moved_div.1 d) (moved_div.1 e)
  ext_twist _ := T.ext_twist _
  kills_twist _ := T.kills_twist _
  koszul h := by simpa using T.koszul h
  mass_twist l h k := T.mass_twist l (by simpa using h) (by simpa using k)
  ext_cone e := by simpa using T.ext_cone (moved_eff e)
  kills_cone e := by simpa using T.kills_cone (moved_eff e)
  cone_add e f := by simpa using T.cone_add (moved_eff e) (moved_eff f)
  cone_twist e d := T.cone_twist (moved_eff e) (moved_div.1 d)
  cone_comm e f := T.cone_comm (moved_eff e) (moved_eff f)
  cone_ext e := T.cone_ext (moved_eff e)
  cut {R M k D} l z m d x := moved_built (by
    simpa [Objects.cost] using T.cut (D := fun i => move φ pos (D i)) l (by simpa) ((move_mono φ pos).comp m) (fun i l => moved_dom.1 (d i l)) x)
  layers h k l := moved_built (T.layers (by simpa using h) (by simpa using k) (moved_liesOn ▸ l))
  glue e f := by simp only [moved_liesOn, map_add]; exact T.glue (moved_eff e) (moved_eff f)

theorem Rules.moved {C K} (r : Rules T C K) : Rules (moved T φ pos) C K := by
  have inh {M N} (i : Inherits T M N) : Inherits (Near.moved T φ pos) M N := fun G p d => i (move_nonneg _ _ p) (moved_dom.1 d)
  refine ⟨r.const, r.one_le, fun h k l => r.segre h k (by simpa using l), fun e => r.summand (moved_eff e), fun {ι _ D M} p d k => moved_built ?_,
    fun p d n a add x y => r.even (move_nonneg _ _ p) (moved_dom.1 d) n a add (fun N i l => x N (inh i) (moved_liesOn ▸ l)) fun N i => by simpa using y N (inh i)⟩
  exact (r.cut (fun i => move_nonneg φ pos (p i)) (fun s => by simpa using moved_dom.1 (d s)) (by simpa using k)).mono fun _ => And.imp_left inh

theorem NormOn.mono {Q ζ b} (h : NormOn T Q ζ a) (l : a ≤ b) : NormOn T Q ζ b := fun _ _ t M m => by
  have := t.nonneg; have := T.mass_nonneg M; grw [h t m, l]

theorem DeepNorm.mono {Q ζ b} (h : DeepNorm T z W Q ζ a) (l : a ≤ b) : DeepNorm T z W Q ζ b := Eventually.mono h fun _ h => h.mono l

variable {Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {D e m ξ η : P → ℝ} {α β : Fin k → P → ℝ} {g : P → Λ}

def patchClass (Θ : Poly P) (D e : P → ℝ) (g : P → Λ) (w : Weight Λ) : Poly P := X (weigh g w (D ⊓ e)) * Θ

end FormsAsCovers.Near
