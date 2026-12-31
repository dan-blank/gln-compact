import GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Main
import GaussianModel.RankTwo.Lattices.HorocycleMeans

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Lattices
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} (Z : Cover 𝒜 Qbar) (A : G → Qbar → F.Sub Unit) (J : ∀ m : ℕ, G → F.Sub (Fin m))

structure IsSurface (r : G → ℝ) (b : ℝ) (S : Set Site) : Prop where
  countable : S.Countable
  disjoint : Disjoint 𝒜.sites S
  on_fn (g a) : On S (A g a)
  on_jets (m g) : On (𝒜.sites ∪ S) (J m g)
  system (g : G) : Z.IsSystem (fun θ => A (g * slide θ)) (fun m θ => J m (g * slide θ)) (r g) b
  near : ∀ η > 0, ∀ᶠ u in 𝓝 1, ∀ g a, dist (A (u * g) a) (A g a) ≤ η
  continuous (m) : Continuous (J m)
  exc_sup (m g) {X} : On Sᶜ X → exc ⊤ (J m g ⊔ X) ≤ r g * exc ⊤ X

abbrev along (g : G) : Pt → F.Sub Unit := fnOf (-angle g) fun θ => A (g * slide θ)

theorem along_lower (g : G) (φ : Adele) (z) : along A (g * slide φ) z = along A g (z + ((φ : Angle), 0)) := by
  have : φ + lift (-angle (g * slide φ)) z.1 = lift (-angle g) (z.1 + φ) := by
    simp only [lift, angle_mul_slide, Angle.coe_neg, Angle.coe_add]; abel_nf
  rw [Prod.add_def, add_zero]; simp only [along, fnOf, ← this, slide_add, mul_assoc]

namespace IsSurface
variable {Z A J} {r : G → ℝ} {b : ℝ} {S : Set Site} (h : Z.IsSurface A J r b S)

include h in
theorem r_lower (g : G) (θ : Adele) : r (g * slide θ) = r g :=
  sub_right_injective (tendsto_nhds_unique (by simpa using (h.system (g * slide θ)).tendsto_rk 0) ((h.system g).tendsto_rk θ))

variable [Complete F] [IsRich F] (s : Z.Standard) {N : SubField F} (m : Z.Moves N)

@[simps] def marked : Leaf.Marked (s.leaf m) where
  fn := along A
  jets g := jetOf fun m θ => J m (g * slide θ)
  r := r
  size := 4 * b
  sites := S
  countable := h.countable
  disjoint := h.disjoint
  on_fn g z := by unfold along fnOf; split; exacts [Class.bot _, h.on_fn ..]
  on_jets _ _ _ := Class.left _ (h.on_jets ..)
  isJets g := ((h.system g).taylor _).1.mono (by simp)
  fn_lower := along_lower A
  jets_lower g φ m θ := by
    induction θ using Submodule.Quotient.induction_on
    rw [← Angle.coe_add, (h.system _).jetOf_coe, (h.system _).jetOf_coe, add_comm, slide_add, mul_assoc]
  corank_fn g := sub_eq_of_eq_add' (eq_add_of_sub_eq ((h.system g).taylor _).2.symm)
  free g m θ a n := by
    rw [← (h.system g).free m (lift 0 θ) a n, Line.jetRank, jetOf, ← left_sup, ← left_top, excess_left₂]; simp
  exc_sup g m θ X o' := by
    obtain ⟨X, o, rfl⟩ : ∃ Y : F.Sub (Fin m), On Sᶜ Y ∧ Y.left Unit = X := ⟨X.comap (.pull Prod.fst), Class.comap _ o', by ext; simp [Unique.forall_iff]⟩
    rw [jetOf, ← left_sup, ← left_top, excess_left₂, excess_left₂]; simpa [h.r_lower] using h.exc_sup m (g * slide (lift 0 θ)) o
  continuous_fn g η p := by
    filter_upwards [((continuous_mul_const g⁻¹).tendsto' g 1 (by simp)).eventually (h.near _ (half_pos p))] with g' n
    refine eventually_most.2 ((((h.system g).eventually_fnOf (-angle g) (‖-angle g'‖ + Adele.cellSize) (half_pos p)).and (eventually_cofinite_ne 0)).mono fun a k θ => ?_)
    exact (dist_triangle _ (A (g * slide (lift (-angle g') θ)) a) _).trans ((add_le_add (by simpa [fnOf, k.2, mul_assoc] using n (g * slide (lift (-angle g') θ)) a)
      (by simpa using k.1 _ (abs_lift_le _ θ))).trans_eq (add_halves η))
  continuous_jets m := by
    simp only [← Angle.coe_zero, (h.system _).jetOf_coe, slide_zero, mul_one]; exact continuous_left.comp (h.continuous m)

end IsSurface
end RankTwoForms.Integers.Orbits.Cover
