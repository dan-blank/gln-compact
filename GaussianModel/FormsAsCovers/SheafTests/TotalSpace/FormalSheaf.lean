import GaussianModel.FormsAsCovers.SheafTests.TotalSpace.SpecialFibre
import GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.ShtukaSatakeRecurrence
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

namespace FormsAsCovers.Tests.Sheaves.Formal
variable {P : Type} {T : Sheaves P} {S Z Z' U V W : P → ℝ} (F : T.Formal Z) {t : T.Ob → ℝ} {a : ℝ}

theorem below (e : T.Eff U) (c : ℝ) (p : 0 ≤ c) (l : ∀ p, U p ≤ c * Z p) : Below U Z := ⟨c, p, fun p => (abs_of_nonneg (e.2 p)).trans_le (l p)⟩

variable (ht : T.IsTest (T.LiesOn S) a t) (z : T.Flat S Z) (pZ : 0 ≤ Z)
include ht z pZ

theorem congr (u : T.Eff U) (le : U ≤ Z) (b : Below (Z - U) S) (f : T.Flat S V) (g : T.Flat S W) (pV : 0 ≤ V) (pW : 0 ≤ W)
    (on : ∀ M, T.LiesOn Z M → T.LiesOn S (T.cone V M) ∧ T.LiesOn S (T.cone W M)) (sup : V ⊔ W ∈ T.Div) (eq : ∀ p, 0 < U p → V p = W p) :
    t (T.cone V (F.cone Z)) = t (T.cone W (F.cone Z)) := by
  have q := thick_liesOn (T := T) S
  suffices ∀ {V X}, T.Flat S V → 0 ≤ V → (∀ M, T.LiesOn Z M → T.LiesOn S (T.cone V M)) → X ∈ T.Div → V ≤ X → (∀ p, 0 < U p → X p = V p) →
      t (T.cone V (F.cone Z)) = t (T.cone X (F.cone U)) from
    (this f pV (on · · |>.1) sup le_sup_left (by simp +contextual [eq])).trans (this g pW (on · · |>.2) sup le_sup_right (by simp +contextual [eq])).symm
  intro V X f pV on x l eq
  have v : T.Eff V := ⟨f.div, pV⟩
  have d : T.Eff (Z - U) := ⟨sub_mem z.div u.1, sub_nonneg.2 le⟩
  have w : T.Eff (X - V) := ⟨sub_mem x f.div, sub_nonneg.2 l⟩
  have bU : Below U Z := below u 1 zero_le_one fun p => by simpa using le p
  have bD : Below (Z - U) Z := below d 1 zero_le_one fun p => by simpa using u.2 p
  have apart : U ⊓ (X - V) = 0 := funext fun p => (u.2 p).eq_or_lt.elim (fun z => by simp [← z, l p]) fun h => by simpa [eq p h] using h.le
  have zero := ((thick_liesOn _).twist (-V) (((thick_liesOn _).cone w (F.liesOn u bU)).inf (liesOn_cone w _) u w (apart ▸ zero_mem _))).mass_eq apart.le
  have first := q.twist (-U) ((F.liesOn d bD).of_isBelow b)
  have last := on _ ((F.liesOn u bU).of_isBelow bU)
  have x := T.cone_ext v (F.add d u bD bU)
  have y := T.cone_add w v (F.cone U)
  rw [sub_add_cancel] at x y
  rw [ht.additive x (q.cone v first) (q.ext₂ x (q.cone v first) last) last, ht.additive y (q.zero zero) (q.ext₂ y (q.zero zero) last) last,
    Box.test_cone f pV ht first, ht.additive.zero (q.zero zero) zero]

end FormsAsCovers.Tests.Sheaves.Formal

namespace FormsAsCovers.Tests.Hecke.Good
open Grand Global NumberField Filter Space Cusp Real Sheaves
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph band step)

variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] (G : Good n N) [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [FormsAsCovers.Graph.IsGauss (Fld n)]
  [Subsingleton (InfinitePlace (Fld n))] {x : P → Pair n} (h : Places Ω (fun p => (x p).chain) fun p => graph (x p).det) (dets : Graph.IsChains fun p => (x p).det)
  [NeZero N] (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N) {σ : ℝ}
include h dets

local notation "𝐙" => G.Z Ω fun p => Pair.chain (x p)
local notation "𝐙'" => G.Z' Ω fun p => Pair.chain (x p)
local notation "𝐒" => G.S Ω fun p => Pair.chain (x p)

end FormsAsCovers.Tests.Hecke.Good
