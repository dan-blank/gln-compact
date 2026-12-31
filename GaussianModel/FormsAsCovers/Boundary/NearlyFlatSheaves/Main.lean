import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.DivisorEquations
import GaussianModel.FormsAsCovers.Boundary.FormalLimit.HorocycleFamily

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower Filter Topology
open Grand (Chain HasField)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsDivisor)
variable {n : ℕ} {P : Type} {c : P → Chain n} {τ β κ u W : P → ℝ} {w : ℝ}

variable (c) in
def fibres (m : ℕ) : P → ℝ := fun p => legs (c p) m.factorial

theorem fibres_mono : Monotone (fibres c) := fun _ _ l _ => legs_mono _ (Nat.factorial_dvd_factorial l) (Nat.factorial_ne_zero _)

variable [Divisors P] [HasField n]

variable (c τ β κ) in
structure Places : Prop where
  units : HasUnits c
  fixed (p) : (c p).IsFixed
  dwells : Dwells c τ
  band : 0 ≤ τ ∧ IsConvex τ ∧ IsConvex (-τ)
  strict : IsDivisor β ∧ 0 ≤ β ∧ β ≤ τ
  edge : IsConvex κ ∧ 0 ≤ κ ∧ τ ≤ 2 • β + κ
  level : ∃ Z, Small c Z ∧ τ - β ≤ κ + Z
  legs (N) : N ≠ 0 → IsConvex (fun p => legs (c p) N) ∧ IsConvex (-fun p => legs (c p) N)

variable (c τ) in
def OnFormal (B : P → ℝ) (t : AdelicVector n) (test : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) : Prop := ∀ ⦃ι : Type 2⦄ ⦃F : Filter ι⦄ [CountableInterFilter F] ⦃S : Support P n⦄
  (A : Family S F), S.chain = c → S.band = τ → (∀ᶠ w in 𝓝[>] 0, Bars.OnHorocycle S w t) →
  ∀ᶠ i in F, (A.T i).act ((A.T i).todd B) (test _ (A.χ i)) ((A.sheaf i).obj {B}) = 0

variable {t : AdelicVector n} {test : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ}

variable (c τ) in
structure Sample (v : P → ℝ) (b : ℕ → P → ℝ) (C k : ℕ) (T : Sheaves P) where
  X : Cones T τ
  χ : T.Ob → ℝ
  const : T.C = C
  test : T.IsTest (fun _ => True) 1 χ
  mass : T.mass (X.obj {τ}) ≤ 1
  cells (m) : X.Dies (k • b m) 0
  age (m : ℕ) (D l) : T.Eff D → X.Dies (D + (m • τ + v)⁺) l → X.Dies D l
  legs (N) : N ≠ 0 → ∀ D l, T.Eff D → X.Dies (D + fun p => legs (c p) N) l → X.Dies D l

theorem OnFormal.eventually {B v} {ψ : ℕ → _} {b : ℕ → P → ℝ} (van : OnFormal c τ B t test) (h : Places c τ β κ) (hw : 0 < w) (age : IsAge c w (Grand.adelicCoordinates n t) v)
    (near : Tendsto ψ atTop (bumps (Grand.adelicCoordinates n t))) (cell : ∀ m, IsDivisor (b m) ∧ Small c (b m - halves c w (ψ m))) (C k : ℕ) :
    ∀ᶠ T in (allPlaces P).rich, ∀ s : Sample c τ v b C k T, T.act (T.todd B) (test T s.χ) (s.X.obj {B}) = 0 := by
  let ι := Σ T, Sample c τ v b C k T
  let F : Filter ι := (allPlaces P).rich.comap Sigma.fst
  have rich : Tendsto (fun i : ι => i.1) F (allPlaces P).rich := tendsto_comap
  have cells (m) : IsCell c F (·.2.X) (halves c w (ψ m)) := ⟨k • b m, (k : ℝ) • _, k, isDivisor_nsmul (cell m).1 k, (cell m).2.smul k, by
    rw [Nat.cast_smul_eq_nsmul, ← smul_add]
    exact nsmul_le_nsmul_right (sub_le_iff_le_add.1 ((sub_sub_cancel ..).trans_le (le_posPart _))) k, .of_forall (·.2.cells m)⟩
  have generic {N} (z : N ≠ 0) : Cancels F (·.2.X) fun p => legs (c p) N := ⟨(h.legs _ z).1.isDivisor, .of_forall (·.2.legs _ z)⟩
  have := van (family rich h.band.1 ⟨_, cells 0⟩ generic (·.2.χ) ⟨C, .of_forall (·.2.const)⟩ h.band.2.1.isDivisor (·.2.test) (·.2.mass)) rfl rfl
    (onHorocycle rich _ _ generic h.units h.fixed hw h.dwells age (near.frequently (.of_forall cells))
      fun m => ⟨_, le_rfl, ((isDivisor_nsmul h.band.2.1.isDivisor m).add age.convex.isDivisor).max .zero, .of_forall (·.2.age m)⟩)
  exact (eventually_comap.1 this).mono fun T e s => e ⟨T, s⟩ rfl

end FormsAsCovers.Boundary.Flat
