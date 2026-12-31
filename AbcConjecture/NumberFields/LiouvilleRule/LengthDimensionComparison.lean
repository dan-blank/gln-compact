import AbcConjecture.NumberFields.LiouvilleRule.Defs
import AbcConjecture.Foundations.WittJets.LiouvillePoints.ExactSystems
import AbcConjecture.Foundations.WittJets.LengthDimension.Main
import AbcConjecture.Foundations.WittJets.LengthDimension.JointLaws
import AbcConjecture.Foundations.WittJets.LevelOperators.WittAction
import AbcConjecture.Foundations.WittJets.LengthDimension.BlockProducts.PolynomialFamilies
import AbcConjecture.Foundations.WittJets.LengthDimension.BlockProducts.CellIdempotents
import AbcConjecture.Foundations.WittJets.LengthDimension.BlockWords

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale relativeFinrank)
open AbcFoundations.WittJets.AutomorphicFormDictionary (Dat BlockActionData Par Mod Head blockOrder₂ above chi abs_relativeLength_sub_relativeDim_le exists_par exists_mod exists_head wordSize₂ wordSize_map
  one_le_wordSize₂)

structure BridgeG : Prop where
  val_M : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ} {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)}
    (d : Dat ζ κ (blockOrder₂ dep) E) {σ : ℝ} {s : Scale} {P : Par}, Nonempty (Blk dep) → P.A = s.A * σ →
      (Scale.M dep s (V := ι → ZMod (p ^ n))).eval (atP ζ E σ) = d.geo.M P
  val_O : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ} {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)}
    (d : Dat ζ κ (blockOrder₂ dep) E) {σ : ℝ} {s : Scale} {P : Par}, Nonempty (Blk dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (Scale.O dep s (V := ι → ZMod (p ^ n))).eval (atP ζ E σ) = d.geo.O P
  val_t : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ} {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)}
    (d : Dat ζ κ (blockOrder₂ dep) E) {σ : ℝ} {s : Scale} {P : Par}, Nonempty (Blk dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (Scale.S dep s (.t z T θ)).eval (atP ζ E σ) =
        d.geo.M P ⊓ d.geo.Y (fun β => ((z β.1.1).val : ℤ)) (chi (above dep T)) 0
          ((above dep T).card * P.A - θ * P.N) ⊔ d.geo.O P
  val_c : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ} {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)}
    (d : Dat ζ κ (blockOrder₂ dep) E) {σ : ℝ} {s : Scale} {P : Par}, Nonempty (Blk dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (Scale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (atP ζ E σ) =
        d.geo.M P ⊓ d.geo.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.geo.O P
  ind_res : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      WittJets.WittPolynomials.indGt dep (JetTheory.Kb p) (WittJets.WittPolynomials.auxiliaryPoint p (JetTheory.Kb p) y) w θ =
        WittJets.WittPolynomials.indGt dep (JetTheory.Kb p)
          (WittJets.WittPolynomials.auxiliaryPoint p (JetTheory.Kb p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}
  {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)} (d : Dat ζ κ (blockOrder₂ dep) E) {P : Par}

variable (ok : P.Ok (blockOrder₂ dep) κ) (hcut : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : Mod d.geo P D}
  (h : Head p (dep := dep) m.a.T D P.N)
abbrev situationAtPrime : BlockActionData dep := ⟨p, W.M, κ, d.geo, P, ok, D, m, hcut, h⟩

end Prime

end AbcNumberFields.G
