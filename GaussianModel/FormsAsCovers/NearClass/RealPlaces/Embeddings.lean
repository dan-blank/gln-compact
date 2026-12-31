import GaussianModel.FormsAsCovers.NearClass.RealPlaces.EmbeddedPatches
import GaussianModel.FormsAsCovers.NearClass.Archimedean.NormBound

namespace FormsAsCovers.Near.Copy
open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup Arch
open MvPolynomial (X rename)

variable {P Q Λ : Type} [PseudoMetricSpace Λ] {Y : Space P} {Z : Space Q} {k : ℕ} {z W D : P → ℝ} {z' W' D' e m ξ η : Q → ℝ}
  {α β : Fin k → Q → ℝ} {g : Q → Λ} {Θ : Poly Q} {T : Sheaves P} {t : ℝ}

theorem deepNorm_of_le {y : P → ℝ} {S ζ a} (n : 0 ≤ y) (le : ∀ p, z p ≤ t * y p) (h : DeepNorm T z W S ζ a) : DeepNorm T y W S ζ a := by
  obtain ⟨l, h⟩ := Eventually.exists h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (l * t)] with j big c χ test M on
  refine h test ⟨on.1, on.2.mono fun p _ => sub_le_sub_left ?_ _⟩
  have : 0 ≤ y p := n p
  show l * z p ≤ j * y p
  grw [le, ← big, mul_assoc]

theorem deepNorm_smul (n : 0 ≤ z) (p : 0 < t) : DeepNorm T (t • z) = DeepNorm T z := by
  ext; exact ⟨deepNorm_of_le n fun _ => le_rfl, deepNorm_of_le (t := t⁻¹) (smul_nonneg p.le n) (by simp [p.ne'])⟩

theorem liesOn_smul (p : 0 < t) : T.LiesOn (t • z) = T.LiesOn z := Copy.liesOn_move (φ := .refl P) (pos := p)

theorem within_mono {y u : P → ℝ} {S c} (n : 0 ≤ z) (le : z ≤ y) (h : Near.Within z W S c u) : Near.Within y W S |c| u :=
  Eventually.mono h fun l h p m lt => (h p m (lt.trans_le' (mul_le_mul_of_nonneg_left (le p) l.cast_nonneg))).trans
    (mul_le_mul (le_abs_self c) (le p) (n p) (abs_nonneg c))

theorem isTube_mono {y} (n : 0 ≤ z') (le : z' ≤ y) (h : IsTube Z z' W' D' e m g ξ η α β) : IsTube Z y W' D' e m g ξ η α β := by
  have convex {S u} (h : NearConvex Z z' W' S u) : NearConvex Z y W' S u :=
    h.imp fun _ => .imp_right fun h ε p => abs_of_pos p ▸ within_mono n le (h ε p)
  have frame {G ξ} {a : Fin k → _} (h : IsNearFrame Z z' W' G ξ a) : IsNearFrame Z y W' G ξ a :=
    ⟨h.1, h.2, h.3, h.4, fun i => let ⟨v, _, a, b, c⟩ := h.flat i; ⟨v, _, within_mono n le a, convex b, convex c⟩⟩
  have weighs {u} (h : NearWeighs Z z' W' e g u) : NearWeighs Z y W' e g u := h.imp fun _ => .imp_right fun h w l => convex (h w l)
  obtain ⟨c, twice⟩ := h.edge.twice
  have up p : c * z' p ≤ |c| * y p := mul_le_mul (le_abs_self c) (le p) (n p) (abs_nonneg c)
  exact ⟨h.1, h.2, h.3, ⟨h.edge.1, h.edge.2, h.edge.3, frame h.edge.left, frame h.edge.right, |c|, fun p j a b d =>
    (twice p j a ((up p).trans_lt b) d).imp fun _ => .imp_right fun _ => by linarith [up p]⟩, h.compact, weighs h.weighs, weighs h.weighs_inf⟩

variable (Y Z z W D z' W' D' e m g) in
structure Copies where
  φ : ℕ → P ↪ Q
  (c r : ℕ → ℝ)
  w : ℕ → Weight Λ
  copy (i) : IsCopy Y Z (φ i)
  fibre (i) : ∃ t > 0, t ≤ r i ∧ z' ∘ φ i = t • z
  same (i) : W' ∘ φ i = W
  fixed (i) : D' ∘ φ i = D
  one_le (i) : 1 ≤ r i
  abs_le (i x) : |w i x| ≤ 1
  band (i q) : 0 < e q → w i (g q) ≠ 0 → W' q ≤ e q + m q
  div (i) : weigh g (w i) (D' ⊓ e) ∈ Z.Div
  rapid (q : ℕ) : Summable fun i => |c i| * r i ^ q

namespace Copies
variable (π : Copies Y Z z W D z' W' D' e m g) (Θ)

noncomputable def patches : Patches P :=
  ⟨π.c, π.r, fun i p => π.w i (g (π.φ i p)), fun i => e ∘ π.φ i, fun i => (e ⊓ m) ∘ π.φ i, fun i => rename (· ∘ π.φ i) Θ⟩

theorem weigh_eq (i) : weigh g (π.w i) (D' ⊓ e) ∘ π.φ i = (π.patches Θ).w i * (D ⊓ (π.patches Θ).e i) :=
  congr((π.patches Θ).w i * ($(π.fixed i) ⊓ (π.patches Θ).e i))

theorem cycle (i) : (π.patches Θ).cycle D i = rename (· ∘ π.φ i) (patchClass Θ D' e g (π.w i)) := by
  rw [patchClass, map_mul, MvPolynomial.rename_X, π.weigh_eq Θ]; rfl

end Copies

end FormsAsCovers.Near.Copy
