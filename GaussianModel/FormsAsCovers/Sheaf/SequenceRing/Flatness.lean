import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.RanksVolumes

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology
open Grand.Toric (points)
open scoped ENNReal

variable {K E ι β : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {D W : Val E → ℝ} {r : ℝ}
  {Y Z : Submodule (Values K)ᵐᵒᵖ X.Amb} {𝒴 𝒵 : Submodule (UltraPower K late)ᵐᵒᵖ X.Lim}

def Absorbs (W : Val E → ℝ) : Prop := ∃ t > (0 : ℝ), t • X.H ≤ W

variable {X} in
theorem Absorbs.nonneg : Absorbs X W → 0 ≤ W := fun ⟨_, p, l⟩ G => (mul_nonneg p.le (X.H_nonneg G)).trans (l G)

variable {X} in
theorem Absorbs.mono (l : D ≤ W) : Absorbs X D → Absorbs X W := fun ⟨t, p, h⟩ => ⟨t, p, h.trans l⟩

variable {X} in
theorem Absorbs.vol_pos : Absorbs X W → 0 < X.vol W := fun ⟨t, p, l⟩ => by
  obtain ⟨q, a, b⟩ := exists_rat_btwn p
  grw [← vol_mono X (D := (q : ℝ) • X.H) (le_trans (fun G => mul_le_mul_of_nonneg_right b.le (X.H_nonneg G)) l), vol_smul X X.polytope (mod_cast a.le)]
  exact mul_pos (pow_pos a _) X.vol_pos

theorem exists_le_H (p : IsPolytope D) : ∃ k : ℕ, D ≤ (k : ℝ) • X.H := by
  obtain ⟨s, -, h⟩ := isPolytope_iff.1 p
  choose c _ l using X.absorbs
  obtain ⟨k, m⟩ := (s.eventually_all.2 fun φ _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (c φ)).exists
  exact ⟨k, fun G => let ⟨φ, i, e⟩ := h G; e ▸ (l φ G).trans (mul_le_mul_of_nonneg_right (m φ i) (X.H_nonneg G))⟩

def gen (W : Val E → ℝ) (𝒵 : Submodule (UltraPower K late)ᵐᵒᵖ X.Lim) : Submodule (Values K)ᵐᵒᵖ X.Amb := ⨆ b ∈ 𝒵, (X.Γ W).map (X.act b)

variable {X}

variable (X D Z 𝒵) in
structure Under : Prop where
  pair : IsPair X.Lim X.Γ (secs X) Z 𝒵
  left : Z ≤ X.Γ D
  right : 𝒵 ≤ secs X D

theorem Under.mono (h : Under X D Z 𝒵) (l : D ≤ W) : Under X W Z 𝒵 := ⟨h.1, h.2.trans (X.Γ_mono l), fun _ m => X.𝒜_mono l (h.3 m)⟩

theorem Under.map (h : Under X D Z 𝒵) {s} (m : s ∈ X.𝒜 W) : Under X (W + D) (Z.map (X.act s)) (𝒵.map (act _ _ s)) :=
  ⟨h.1.map s, (Submodule.map_mono h.2).trans (map_act_le X m D), Submodule.map_le_iff_le_comap.2 fun _ k => X.mul_mem m (h.3 k)⟩

variable {s s' : Set (ι → X.Lim)}

end FormsAsCovers.Sheaf.Ring
