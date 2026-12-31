import GaussianModel.FormsAsCovers.NearClass.RealPlaces.Thom

namespace FormsAsCovers.Infinity.True.Tubes

open Grand Grand.Limit Real Set Filter Topology NumberField
open FormsAsCovers.Graph hiding seen
open Near.Copy hiding exists_tube exists_tubes
open FormsAsCovers.Tests.Flat (IsUnits Label std seen)
open FormsAsCovers.Tube (view)
open Deep (Sits Finds OnTube)
open Patch (rho)
open Pole (IsGood IsUnder cutOff eventually_unique legs_det isQuaternion_det)

variable {n j N d : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {pr : P → Pair n} {i : 𝓞 (Fld n)}

variable (pr) in
def IsThin (ε : ℝ) (W e m : P → ℝ) : Prop := ∃ C, ∀ p b, 0 < e p → Patch.InPatch (view (pr p).chain 1) ε b →
  0 < W p ∧ W p ≤ (C - log (rho b)) * (pr p).chain.z ∧ (0 < m p → (-log (rho b) - C) * (pr p).chain.z ≤ 2 * W p)

variable [NeZero n] {W D : P → ℝ} {ε δ : ℝ} {t l : Fin (frank n) → Fin n → ℤ} {K : Patch.Complexify n (frank n)}

noncomputable abbrev polyOf (u : Thom.Slot (frank n) → (whole (Many n P j)).Div) : Tests.Poly (Many n P j) :=
  Thom.thomPoly (Thom.slots fun s => MvPolynomial.X (R := ℝ) (u s).1)

variable (K) in
structure IsTrue (T : Tubes j N d pr W D ε δ t l) (u : Thom.Slot (frank n) → (whole (Many n P j)).Div) : Prop where
  thin : IsThin (Many.pair pr) ε (W ·.2) T.e T.data.m
  values (s h p b x) : Sees K N pr ε h p b x → (u s).1 (h, p) = (pr p).chain.z * slot s (Polar.move (.of (toComplex K h.1.1.1)) 1 x)
  close : ∃ c, ∀ q : Many n P j, max |T.data.ξ q - (u (.inl false)).1 q| |T.data.η q - (u (.inl true)).1 q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z)
  thom : Near.IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) (u (.inl false)) (u (.inl true)) (polyOf u)

variable [IsGauss (Fld n)] (hi : i * i = -1) (two : fdeg n = 2) (bases : IsBases i K t l) (U : IsUnits fun p => (pr p).chain) {y : ℝ} (py : 0 < y)
  (good : ∀ p, pr p ∈ Pole.good n y)
include hi two bases U py good

end FormsAsCovers.Infinity.True.Tubes
