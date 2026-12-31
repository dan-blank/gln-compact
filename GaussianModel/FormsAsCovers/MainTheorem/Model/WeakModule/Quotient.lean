import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.ThickQuotient
import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Subquotient
import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.RowExtension

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Summit.Near
open GaussianFoundations.TestsBoundedBy (odd spare)

variable {P F L S α : Type} [Divisors P] [OpField F] [OpField L] [Ring S] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b v : Deg H} {G : Degrees H}
  {θ η r : ℝ} {n : Deg H → ℕ} {sec : (P → ℝ) → AddSubgroup S}

local notation "𝐡" => Tests.Space.polar H

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable (F n) in
structure Flag where
  (E W B : ∀ a : Deg H, Matrix (Fin (n a)) (Fin (n a)) F)
  idem (a : Deg H) : E a * E a = E a
  reg (a : Deg H) : (1 - E a) * W a * B a * ((1 - E a) * W a) = (1 - E a) * W a

namespace Flag
variable (f : Flag F n)

@[simps] def map (φ : F →+* L) : Flag L n := ⟨(f.E · |>.map φ), (f.W · |>.map φ), (f.B · |>.map φ), fun a => by rw [← Matrix.map_mul, f.idem],
  fun a => by simpa only [_root_.map_mul, _root_.map_sub, _root_.map_one] using! congrArg φ.mapMatrix (f.reg a)⟩

structure In (R : Rows F G n sec) : Prop where
  isConvex {a : Deg H} : G a → IsConvex a.1
  low : R.Keeps (Mx.img <| f.E ·)
  high : R.Keeps (Mx.img <| f.W ·)

def act (M : Matrix (Fin (n b)) (Fin (n a)) F) := (1 - f.E b) * M * (f.W a * f.B a)

namespace In
variable {f} {R : Rows F G n sec} (h : f.In R) {s : S}
include h

theorem factor {W : ∀ a, Matrix (Fin (n a)) (Fin (n a)) F} (k : R.Keeps (Mx.img <| W ·)) (m : s ∈ sec ↑(b - a)) : ∃ C : Matrix (Fin (n b)) (Fin (n a)) F, R.act a b s * W a = W b * C := by
  by_cases g : G a ∧ G b; swap; exact ⟨0, by simp [R.off s g]⟩
  exact Mx.img_le_img.1 (by rintro _ ⟨v, rfl⟩; simpa using k.mem (h.isConvex g.1) (h.isConvex g.2) m ⟨v, rfl⟩)

theorem absorb (m : s ∈ sec ↑(b - a)) : (1 - f.E b) * R.act a b s * (1 - f.E a) = (1 - f.E b) * R.act a b s := by
  obtain ⟨C, e⟩ := h.factor h.low m
  rw [Matrix.mul_sub, Matrix.mul_assoc _ _ (f.E a), e, ← Matrix.mul_assoc, one_sub_mul, f.idem]; simp

theorem comm (m : s ∈ sec ↑(b - a)) : f.act (R.act a b s) * ((1 - f.E a) * f.W a) = (1 - f.E b) * R.act a b s * f.W a := by
  rw [act, ← h.absorb m]; simpa only [Matrix.mul_assoc] using congrArg (fun x : Matrix (Fin (n a)) (Fin (n a)) F => (1 - f.E b) ⬝ R.act a b s ⬝ x) (f.reg a)

@[simps] def rows : Rows F G n sec where
  act a b s := f.act (R.act a b s)
  add m k := by simp only [act, R.add m k, Matrix.mul_add, Matrix.add_mul]
  mul {a b c s t} g m k := by
    obtain ⟨C, e⟩ := h.factor h.high m
    rw [← R.mul g m k]
    simpa only [act, Matrix.mul_assoc, ← Matrix.mul_assoc (R.act a b s), e] using congrArg (· * (C * f.B a)) (h.comm k)
  off s g := by simp [act, R.off s g]
  one := R.one

end In

end Flag

theorem Invariant.closure {U : Submodule Fᵐᵒᵖ (α → F)} (h : Invariant U) : Invariant (Rk.closure U) := fun g v m => by
  obtain ⟨W, e⟩ := Mx.exists_eq_img (saturated_iff_fg.1 (Rk.closed_closure U))
  have turn (g : 𝔖) (W : Matrix α α F) u : (g • W) *ᵥ (g • u) = g • (W *ᵥ u) := funext fun _ => by simp [mulVec, dotProduct, Finset.smul_sum]
  obtain ⟨u, rfl⟩ := ((Rk.closure_mono (X := U) (Y := Mx.img ((spare g)⁻¹ • W)) fun v m => let ⟨u, q⟩ := e.le (Rk.le_closure _ (h g v m))
    ⟨_, (turn (spare g)⁻¹ W u).trans (inv_smul_eq_iff.2 q)⟩).trans (saturated_iff_fg.2 (Mx.fg_img ((spare g)⁻¹ • W))).closure_eq.le) m
  exact e.ge ⟨spare g • u, by rw [Mx.lin_apply, Mx.lin_apply, ← turn, smul_inv_smul]⟩

namespace Action
variable [Consts Y.C F] (A : Action G (emb Y.C F)) (Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (A.n a) → F)) {s : Y.Ring}

structure Follows {E : Tests.Filtration (convex P) d S} (φ : F →+* L) (N : Rows L G A.n E.sec) : Prop where
  one {a b : Deg H} : a.1 ≤ b.1 → N.act a b 1 = (A.R.act a b 1).map φ
  keeps {W : ∀ a, Matrix (Fin (A.n a)) (Fin (A.n a)) F} : (∀ a i j, Lies (.range TestsBoundedBy.odd) (W a i j)) → A.R.Keeps (Mx.img <| W ·) →
    (∀ ⦃b : Deg H⦄, IsConvex b.1 → G b → ∀ ε > 0, ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (W (b + θ • 𝐡)) ≤ Mx.rk (W b) + ε) → N.Keeps fun a => Mx.img ((W a).map φ)

structure Truth {Y' : X.Over} (φ : F →+* Y'.C) (N : Rows Y'.C G A.n Y'.all.sec) : Prop extends A.Follows φ N where
  odd {x : F} : Lies (.range odd) x → Lies (.range odd) (φ x)
  const {a : Deg H} (c) : N.act a a (Y'.const c) = ev (UltraPower.mk late c) • N.act a a 1

variable {A Z}

end Action

end FormsAsCovers.Summit.Weak
