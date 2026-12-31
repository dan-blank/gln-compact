import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Defs

open Matrix Polynomial Filter Topology

noncomputable section
namespace MumfordTateTateForms.A
open MumfordTateTateForms.Q MumfordTateTateForms.T MumfordTateTateForms.N
open MumfordTateTateForms.V (UniversalCover₂)

def Der {S : Finset ℂ} {x : Pl S} (F F' : UniversalCover₂ x → ℂ) : Prop :=
  ∀ y : UniversalCover₂ x, ∃ g : ℂ → ℂ, AnalyticAt ℂ g y.1.1 ∧ (∀ᶠ y' in 𝓝 y, F y' = g y'.1.1) ∧ F' y = deriv g y.1.1

variable {n : ℕ} {Δ : Seeded n}
section
variable {M e N b η : ℕ} {r : (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod N)} (Λ : Short Δ M e N b η r)
def Int (u : Λ.G → UniversalCover₂ Δ.x → ℂ) : Prop := (∀ g, Hol (u g)) ∧ (∀ g γ y, u g (γ • y) = u (g * Λ.ρ γ) y) ∧
  ∃ Q : ℤ[X][X], Q.Monic ∧ ∀ g y, Q.eval₂ (aeval y.1.1).toRingHom (u g y) = 0
def Tame (s : ℤ[X]) : Prop := ∀ u u' : Λ.G → UniversalCover₂ Δ.x → ℂ, Int Λ u → (∀ g, Der (u g) (u' g)) →
  Int Λ fun g y => (M : ℂ) ^ b * aeval y.1.1 s * u' g y
open Classical in
def Deck : Prop := ∀ (P : MvPolynomial (Λ.G × Λ.G) ℤ) (a : Fin n → ZMod N), ∃ (q : ℤ[X]) (s : ℕ → ℤ), q ≠ 0 ∧ ∀ w, 0 < w.im →
  At (.mk fun j => s j / M ^ j) (Δ.κ w).1.1 (aeval (Δ.κ w).1.1 q * ∑ g ∈ Λ.fin.elems with g.1.1 *ᵥ (fun i => (Δ.δ i : ZMod N)) = a,
    MvPolynomial.aeval (fun k => Λ.h k.1 (k.2 * g) (Δ.κ w)) P)
def Moves (σ : ℂ ≃+* ℂ) (y : UniversalCover₂ Δ.x) (γ : Λ.G) : Prop := ∀ k g, σ (Λ.h k g y) = Λ.h k (g * γ) y
end

variable (Δ) in
structure Tower (l : ℕ) where
  M : ℕ
  C : ℕ
  M_ne : M ≠ 0
  r : (a : ℕ) → (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod (l ^ a))
  Λ : ∀ a, Short Δ M ((a + 2) ^ C) (l ^ a) ((a + 2) ^ C) a (r a)

def Simple (Δ : Seeded n) : Prop :=
  Submodule.span ℚ (Set.range fun g => (Δ.ρ g).1.map (Int.cast : ℤ → ℚ)) = ⊤

structure Dat (n l w : ℕ) where
  Δ : Seeded n
  simple : Simple Δ
  uni : ∃ g, (Δ.ρ g).1 ≠ 1 ∧ IsNilpotent ((Δ.ρ g).1 - 1)
  T : Tower Δ l
  s : ℤ[X]
  s_sq : Squarefree (s.map (Int.castRingHom ℚ))
  s_eq : ∀ z : ℂ, aeval z s = 0 ↔ z ∈ Δ.S
  tame : ∀ a, Tame (T.Λ a) s
  deck : ∀ a, Deck (T.Λ a)
  gen : ∀ a, (T.Λ a).G = Subgroup.closure (Set.range (T.r a) ∪ Set.range fun γ => ((T.Λ a).ρ γ).1)
  Y : UniversalCover₂ Δ.x → Matrix (Fin n) (Fin n) ℂ
  Y_mod : ∀ a b, Mod fun y => Y y a b
  Y_unit : ∀ y, IsUnit (Y y)
  Y_mon : ∀ g y, Y (g • y) * (Δ.ρ g).1.map (↑) = Y y
  A : Matrix (Fin n) (Fin n) ℤ[X]
  A_eq : ∀ a b, Der (fun y => Y y a b) fun y => (A.map (aeval y.1.1) * Y y) a b / aeval y.1.1 s
  f : Fin n → ℕ → ℤ
  f_eq : ∀ a u, 0 < u.im → At (.mk fun j => f a j / T.M ^ j) (Δ.κ u).1.1 ((Y (Δ.κ u) *ᵥ fun b => (Δ.δ b : ℂ)) a)
  J : Matrix (Fin n) (Fin n) ℤ
  J_ne : J.det ≠ 0
  B : Matrix (Fin n) (Fin n) ℤ[X]
  i : ℕ
  form : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, (Y y)ᵀ * B.map (aeval y.1.1) * Y y = (c * aeval y.1.1 s ^ i) • J.map (↑)
  Δ₀ : Seeded 2
  simple₀ : Simple Δ₀
  T₀ : Tower Δ₀ l
  deck₀ : ∀ a, Deck (T₀.Λ a)
  det₀ : ∀ g, (Δ₀.ρ g).1.det = 1
  cyc : ∀ p v σ a, p ≠ l → Over p v → Frob p v σ → (T₀.r a σ⁻¹).1.det = p
  mult : ∀ a σ, (T.r a σ).1ᵀ * md _ J * (T.r a σ).1 = (T₀.r a σ).1.det ^ w • md _ J

namespace Dat
variable {l w : ℕ} (D : Dat n l w) (h : Fin n → ℕ)
abbrev MX (n : ℕ) := Matrix (Fin n) (Fin n) ℤ[X]
def Cg (q : ℕ) (U V : MX n) : Prop := ∀ a b, (q : ℤ[X]) ∣ U a b - V a b
def Hor (p q E : ℕ) (P : MX n) : Prop :=
  Cg q ((D.s * expand ℤ p D.s) • P.map derivative - ((E : ℤ[X]) * derivative D.s * expand ℤ p D.s) • P)
    (expand ℤ p D.s • (D.A * P) - ((p : ℤ[X]) * X ^ (p - 1) * D.s) • (P * D.A.map (expand ℤ p))) ∧ ∀ a b, (p ^ h b : ℤ[X]) ∣ P a b
open Classical in
def Wit (d : ℕ∞) (q : ℕ → ℕ → (ℕ → MX n) → Prop) : Prop := ∃ (b e C : ℕ) (E : Set ℕ), b < e ∧ Fat E ∧ ∀ p ∈ E, p.Prime →
  ∃ P : ℕ → MX n, q p C P ∧ (∀ j : ℕ, 0 < j → j ≤ d → (∀ a b, (P j a b).natDegree ≤ C * C * p * j) ∧ D.Hor h p (p ^ j) (C * p * j) (P j)) ∧
    ∀ v σ, Over p v → Frob p v σ → ∃ g : Fin n × Fin n → Matrix (Fin n) (Fin n) ℤ,
      (∀ y : Matrix (Fin n) (Fin n) (ZMod (l ^ e)), l ^ b • y ∈ Submodule.span (ZMod (l ^ e)) (Set.range fun k => md (l ^ e) (g k))) ∧
      ∀ k, p ≤ C * ((Finset.range p).filter fun z : ℕ => ∃ (y : UniversalCover₂ D.Δ.x) (t : ℤ), y.1.1 = z ∧ t ^ 2 ≤ C * p ^ w ∧
        (∀ j : ℕ, 0 < j → j ≤ d → (p ^ j : ℤ) ∣ ((P j).map (eval ((z : ℤ) ^ p ^ j))).trace - t * D.s.eval ((z : ℤ) ^ p ^ j) ^ (C * p * j)) ∧
        ∀ a (ha : l ^ e ∣ l ^ a), ∃ γ, Moves (D.T.Λ a) σ y γ ∧ γ.1.1.trace = t ∧
          γ.1.1.map (ZMod.castHom ha (ZMod (l ^ e))) = md _ (g k)).card
def fm (q : ℕ) (a : Fin n) (j : ℕ) : ZMod q := D.f a j * (D.T.M : ZMod q)⁻¹ ^ j
end Dat

def Semi {n : ℕ} (Δ : Seeded n) : Prop := ∀ U : Submodule ℚ (Fin n → ℚ), (∀ g, ∀ v ∈ U, (Δ.ρ g).1.map (↑) *ᵥ v ∈ U) →
  ∃! U' : Submodule ℚ (Fin n → ℚ), IsCompl U U' ∧ ∀ g, ∀ v ∈ U', (Δ.ρ g).1.map (↑) *ᵥ v ∈ U'

structure Lin (n : ℕ) (J : Matrix (Fin n) (Fin n) ℤ) where
  Δ : Seeded n
  pure : Simple Δ ∨ (Semi Δ ∧ ∀ v : Fin n → ℤ, (∀ g, (Δ.ρ g).1 *ᵥ v = v) → v = 0)
  J_ne : J.det ≠ 0
  Y : UniversalCover₂ Δ.x → Matrix (Fin n) (Fin n) ℂ
  Y_mod : ∀ a b, Mod fun y => Y y a b
  Y_unit : ∀ y, IsUnit (Y y)
  Y_mon : ∀ g y, Y (g • y) * (Δ.ρ g).1.map (↑) = Y y
  conn : ∃ (A : Matrix (Fin n) (Fin n) ℂ[X]) (s : ℂ[X]), (∀ z ∉ Δ.S, s.eval z ≠ 0) ∧
    ∀ a b, Der (fun y => Y y a b) fun y => (A.map (eval y.1.1) * Y y) a b / s.eval y.1.1
  f : Fin n → PowerSeries ℂ
  f_eq : ∀ a u, 0 < u.im → At (f a) (Δ.κ u).1.1 ((Y (Δ.κ u) *ᵥ fun b => (Δ.δ b : ℂ)) a)
  form : ∃ (B : Matrix (Fin n) (Fin n) ℂ[X]) (s : ℂ[X]), (∀ z ∉ Δ.S, s.eval z ≠ 0) ∧
    ∀ y, (Y y)ᵀ * B.map (eval y.1.1) * Y y = s.eval y.1.1 • J.map (↑)

def Dat.lin {n l w : ℕ} (D : Dat n l w) : Lin n D.J where
  Δ := D.Δ
  pure := .inl D.simple
  J_ne := D.J_ne
  Y := D.Y
  Y_mod := D.Y_mod
  Y_unit := D.Y_unit
  Y_mon := D.Y_mon
  conn := by
    refine ⟨D.A.map (Polynomial.map (algebraMap ℤ ℂ)), D.s.map (algebraMap ℤ ℂ), fun z hz => ?_, fun a b => ?_⟩
    · rw [eval_map_algebraMap]
      exact fun e => hz ((D.s_eq z).1 e)
    · convert D.A_eq a b using 2 with y
      rw [eval_map_algebraMap, Matrix.map_map]
      congr 1
      refine congrFun (congrFun (congrArg (· * D.Y y) ?_) a) b
      ext a b
      simp only [Matrix.map_apply, Function.comp, eval_map_algebraMap]
  f a := .mk fun j => D.f a j / D.T.M ^ j
  f_eq := D.f_eq
  form := by
    obtain ⟨c, hc, h⟩ := D.form
    refine ⟨D.B.map (Polynomial.map (algebraMap ℤ ℂ)), C c * (D.s.map (algebraMap ℤ ℂ)) ^ D.i, fun z hz => ?_, fun y => ?_⟩
    · have : aeval z D.s ≠ 0 := fun e => hz ((D.s_eq z).1 e)
      rw [eval_mul, eval_C, eval_pow, eval_map_algebraMap]
      exact mul_ne_zero hc (pow_ne_zero _ this)
    · rw [eval_mul, eval_C, eval_pow, eval_map_algebraMap, ← h y, Matrix.map_map]
      congr 2
      ext a b
      simp only [Matrix.map_apply, Function.comp, eval_map_algebraMap]

end MumfordTateTateForms.A
