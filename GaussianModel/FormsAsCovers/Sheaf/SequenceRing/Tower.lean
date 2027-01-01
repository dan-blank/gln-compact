import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Flatness
import GaussianModel.FormsAsCovers.Sheaf.FreeMatrices
import GaussianModel.AllRanks.Complexes.ReesAlgebra

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology FormsAsCovers.Sheaf.Ring CategoryTheory
open Grand.Toric (seg)
open Grand.GradedComplexes (Rees)
open scoped ENNReal

structure Tower (I G : Type) [AddCommGroup G] [Module ℚ G] where
  𝒰 : Ultrafilter I
  K : Type
  [field : OpField K]
  [algebra : Algebra ℚ K]
  E : I → Type
  [group : ∀ i, AddCommGroup (E i)]
  [module : ∀ i, Module ℚ (E i)]
  d : ℕ
  Y (i) : Variety K (E i) d
  deg (i) : G →+ Val (E i) → ℝ
  H : G
  f : G
  φ (i) : E i
  deg_f (i) : deg i f = seg (φ i)
  polytope (i) : IsPolytope (deg i H)
  absorbs (i) : Ring.Absorbs (Y i) (deg i H)
  le (a) : ∃ n : ℕ, ∀ i, deg i a ≤ (n : ℝ) • deg i (H + f)
  huge : Tendsto (fun i => (Y i).vol (deg i H) / (Y i).vol (deg i (H + f))) 𝒰 (𝓝 0)

namespace Tower

attribute [instance] field algebra group module

variable {I G ι κ : Type} [AddCommGroup G] [Module ℚ G] [Fintype ι] (T : Tower I G) {a b w : G} {q : ℚ} {n : ℕ} {r s ε : ℝ}

@[simp] theorem deg_smul (i) (q : ℚ) (a) : T.deg i (q • a) = (q : ℝ) • T.deg i a := map_ratCast_smul _ ℚ ℝ q a

theorem f_nonneg (i v) : 0 ≤ T.deg i T.f v := T.deg_f i ▸ Toric.seg_nonneg _ v

abbrev h (J : ℕ) : G := T.H + (J : ℚ)⁻¹ • T.f

def Nef (a : G) : Prop := ∀ i, IsPolytope (T.deg i a)

def Pos : Set G := {a | ∀ᶠ q : ℚ in 𝓝[>] 0, T.Nef (a - q • (T.H + T.f))}

variable {T} in theorem Nef.add (h : T.Nef a) (k : T.Nef b) : T.Nef (a + b) := fun i => by simpa using (h i).add (k i)
variable {T} in theorem Nef.congr (h : T.Nef a) (e : a = b := by module) : T.Nef b := e ▸ h

theorem nef_H : T.Nef T.H := T.polytope
theorem nef_f : T.Nef T.f := fun i => by simp [deg_f]
theorem nef_one : T.Nef (T.H + T.f) := T.nef_H.add T.nef_f
theorem absorbs_h (i J) : Ring.Absorbs (T.Y i) (T.deg i (T.h J)) := (T.absorbs i).mono fun v => by have := T.f_nonneg i v; simp; positivity
theorem absorbs_one (i) : Ring.Absorbs (T.Y i) (T.deg i (T.H + T.f)) := by simpa using T.absorbs_h i 1

abbrev Seq : Type := ∀ i, (T.Y i).Lim

def filt (a : G) : AddSubgroup T.Seq where
  carrier := {s | ∀ i, s i ∈ (T.Y i).𝒜 (T.deg i a)}
  zero_mem' _ := zero_mem _
  add_mem' h k i := add_mem (h i) (k i)
  neg_mem' h i := neg_mem (h i)

instance : SetLike.GradedMonoid T.filt where
  one_mem i := by simpa using (T.Y i).const_mem 1
  mul_mem _ _ _ _ h k i := by simpa using (T.Y i).mul_mem (h i) (k i)

def ξ (J : ℕ) : T.Seq := fun i => (T.Y i).unit ((J : ℚ)⁻¹ • T.φ i)

abbrev size (i : I) : ℝ := (T.Y i).vol (T.deg i (T.H + T.f))

theorem size_pos (i) : 0 < T.size i := (T.absorbs_one i).vol_pos

structure Tends (x : I → ℝ≥0∞) (r : ℝ) : Prop where
  fin (i) : x i ≠ ∞
  lim : Tendsto (fun i => (x i).toReal / T.size i) T.𝒰 (𝓝 r)

def lim (x : I → ℝ≥0∞) : ℝ := limUnder T.𝒰 fun i => (x i).toReal / T.size i

variable {x y : I → ℝ≥0∞}

theorem tends_lim (z : 0 ≤ r) (h : ∀ i, x i ≤ .ofReal (r * T.size i)) : T.Tends x (T.lim x) := ⟨fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i),
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := 0) (b := r)).ultrafilter_le_nhds' (T.𝒰.map fun i => (x i).toReal / T.size i) <| Ultrafilter.mem_map.2 <| univ_mem' fun i =>
    have := T.size_pos i; ⟨by positivity, (div_le_iff₀ this).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) (h i))⟩).imp fun _ => And.right⟩

variable {T} in
theorem Tends.add (h : T.Tends x r) (k : T.Tends y s) : T.Tends (fun i => x i + y i) (r + s) :=
  ⟨by simp [h.1, k.1], by simpa only [ENNReal.toReal_add (h.1 _) (k.1 _), add_div] using h.2.add k.2⟩

variable {T} in
theorem Tends.le (h : T.Tends x r) (k : T.Tends y s) (l : ∀ᶠ i in T.𝒰, x i ≤ y i) : r ≤ s :=
  le_of_tendsto_of_tendsto h.2 k.2 (l.mono fun i l => div_le_div_of_nonneg_right (ENNReal.toReal_mono (k.1 i) l) (T.size_pos i).le)

theorem vol_le {i D} (l : D ≤ (n : ℝ) • T.deg i (T.H + T.f)) : (T.Y i).vol D ≤ n ^ T.d * T.size i := (vol_mono _ l).trans (vol_nat_smul _ (T.nef_one i) n).le

def vol (a : G) : ℝ := T.lim fun i => Rk ((T.Y i).Γ (T.deg i a)) ⊥

theorem tends_vol (a) : T.Tends (fun i => Rk ((T.Y i).Γ (T.deg i a)) ⊥) (T.vol a) :=
  let ⟨n, l⟩ := T.le a; T.tends_lim (r := n ^ T.d) (by simp) fun i => by grw [Rk_Γ, T.vol_le (l i)]

def image (m : κ → ι → T.Seq) (D : ι → G) (i : I) : Submodule (Values T.K)ᵐᵒᵖ (κ → (T.Y i).Amb) :=
  (Submodule.pi .univ fun j => (T.Y i).Γ (T.deg i (D j))).map (.pi fun k => row (m k · i))

def rank (m : κ → ι → T.Seq) (D : ι → G) : ℝ := T.lim fun i => Rk (T.image m D i) ⊥

variable [DecidableEq G]

abbrev ring := Rees.deg T.filt

def ρ ⦃V W : Free T.ring⦄ (f : V ⟶ W) : ℝ := T.rank (fun k j => Rees.val _ (Free.mat f k j)) V.deg

end Tower

end FormsAsCovers.Sheaf
