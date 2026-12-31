import GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.SingleRow

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Model.Over Transport.Seeds
open Transport (Ultra IsSpare)
open Rate.Seed (dim dim_mono)
open Tests.Filtration (of_one)

variable {P I ι : Type} [Divisors P] {d n₀ R : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H}

namespace Roofs

variable {𝒰 : Ultrafilter I} (L : Ultra n₀ 𝒰 M M') {t a b c f w U T : Deg H} {φ : X.E n₀} {δ : ℝ}

def scaled (g : Shifted M t) (φ : X.E n₀) (U : Deg H) : Shifted M (U + t) := .comp (.central M U (Y.all.cen U ⟨_, scalar_central Y φ⟩)) g

theorem shifted_scaled (g : Shifted M t) (l : ∀ p, X.val n₀ p φ ≤ U.1 p) (e : a + U = c) (x) :
    (shifted L (scaled g φ U)).app a b x = (shifted L g).app c b (mul M' a c (scalar Y' φ) x) := by
  subst e
  have := L.comp (c := b) (fun _ => mul M a (a + U) (scalar Y φ)) fun _ => ModuleCat.ofHom (g.app _ b)
  rw [L.scalar (by rwa [add_sub_cancel_left]), mul, add_sub_cancel_left] at this
  exact congr($this x)

variable (M) in
def idle : M ⟶ M.twist 0 := (Shifted.central M 0 1).toHom

theorem shifted_ofHom_app_eq_id : (Shifted.ofHom (idle M)).app a a = .id := congrArg ModuleCat.Hom.hom ((Axes.one_comp_act M (add_zero a).symm 1).trans (M.act_one a))

theorem shifted_ofHom (g : M ⟶ M.twist t) (e : a + t = b) : (shifted L (.ofHom g)).app a b = (via ((Copy.ofUltra L).hom g) a b).hom := by
  subst e
  rw [via, Copy.ofUltra_app, ← L.one (sub_self (a + t).1).ge]
  exact congrArg ModuleCat.Hom.hom (.trans (by rw [mul, sub_self, of_one]; rfl) (L.comp ..))

def back (B : Submodule Y.Cᵐᵒᵖ (Bool → M.obj T)) (a : Deg H) : Submodule Y.Cᵐᵒᵖ (Bool → M.obj a) := ⨅ s, B.comap ((mul M a T s).hom.compLeft Bool)

theorem u_mul {a : ι → Deg H} (G : Roof M a R) (i u s x) : (G.u i u).app c (mul G.F.M b c s x) = mul M (b + a i) (c + a i) s ((G.u i u).app b x) := by
  rw [map_mul_apply, mul, mul, add_sub_add_right_eq_sub]

theorem le_back {a : ι → Deg H} (G : Roof M a R) {i} (g : Shifted M t) {B : Submodule Y.Cᵐᵒᵖ (Bool → M.obj T)} {Φ : Finset (X.E n₀)}
    (gen : ∀ {V : Submodule Y.Cᵐᵒᵖ (G.F.M.obj (w + U))}, (∀ φ ∈ Φ, ∀ v, mul G.F.M w (w + U) (scalar Y φ) v ∈ V) → ⊤ ≤ V)
    (h : ∀ φ ∈ Φ, ∀ x ∈ G.row i w, (fun c => g.app _ T (mul M _ (w + U + a i) (scalar Y φ) (x c))) ∈ B) (top : w + U + a i + t = T) (e : b + a i + t = c) :
    (G.row i b).map ((g.app _ c).compLeft Bool) ≤ back B c := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine (Submodule.mem_iInf _).2 fun s => Eq.subst (motive := (· ∈ B)) (funext fun u => ?_)
    (gen (V := B.comap (.pi fun u => g.app (w + U + a i) T ∘ₗ ((G.u i u).app _).hom)) (fun φ m v => ?_) (x := mul G.F.M b _ s x) trivial)
  · exact (congrArg _ (u_mul G i u s x)).trans (shifted_mul g e top ..)
  · exact Eq.subst (motive := (· ∈ B)) (funext fun u => congrArg (g.app _ T) (u_mul G i u _ v).symm) (h φ m _ ⟨v, rfl⟩)

variable [∀ a, IsLat Y.C (M.obj a)]

theorem le_defect (V : Submodule Y.Cᵐᵒᵖ (Bool → M.obj a)) : dim V ⊥ ≤ Model.dim M a + defect V := by
  have : _ ≤ Model.dim M a := dim_mono (le_top (a := V.map (.proj true))) le_rfl
  linarith [defect_eq V]

theorem corank_row {a : ι → Deg H} {g} (reg : Model.Over.IsRegular M) (G : Roof M a R) (i u) (c : Cv g) (low : Cv (w + a i - d • g)) (n : ℕ) (e : w + n • g = b) :
    Model.dim M (b + a i) - dim ((G.row i b).map (.proj u)) ⊥ ≤ (d + 1) ^ n * (Model.dim M (w + a i) - dim ((G.row i w).map (.proj u)) ⊥) := by
  induction n generalizing b with
  | zero => obtain rfl : w = b := by simpa using e
            rw [pow_zero, one_mul]
  | succ n ih =>
    grw [pow_succ', mul_assoc, ← ih rfl]
    refine corank_le reg c (low.add (c.nsmul n)).is (by rw [← e]; module) ?_
    rintro s - _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, ⟨_, rfl⟩, u_mul G i u s x⟩

theorem defect_back (reg : Model.Over.IsRegular M) (p : SeparatedConstantPair M R) (ca : Cv a) (cf : Cv f) (cT : Cv (T - a)) (deg : ∀ l ≤ R, ∀ p, X.val n₀ p (l • φ) ≤ f.1 p)
    (thin : loss M T (T + f) 1 ≤ δ) {W : Submodule Y.Cᵐᵒᵖ (Bool → M.obj (T + f))} (graph : defect W ≤ δ) :
    letI B := back (⨅ l : Fin (R + 1), W.comap (p.move T _ (scalar Y (l.1 • φ)) l)) a
    defect B ≤ (d + 1) * (3 * δ) ∧ defect (⨆ l : Fin (R + 1), B.map (p.move a (a + f) (scalar Y (l.1 • φ)) l)) ≤ (d + 1) * δ := by
  generalize e : (⨅ l : Fin (R + 1), W.comap (p.move T _ (scalar Y (l.1 • φ)) l)) = B
  have into {x} (m : x ∈ B) := (Submodule.mem_iInf _).1 (e.ge m)
  refine ⟨(defect_le reg ca cT (V := B) fun s _ => iInf_le _ s).trans ?_, (defect_le reg (ca.add cf) cT.is (V := W) fun s m => iSup_le fun l => ?_).trans (by gcongr)⟩
  · have := (of_loss thin (U := B ⊓ (LinearMap.proj true).ker) (V := W ⊓ (LinearMap.proj true).ker) fun x m =>
      ⟨by simpa only [Fin.val_zero, zero_smul, scalar_zero] using! into m.1 0, (congrArg (mul M T _ 1) m.2).trans (map_zero _)⟩).1
    gcongr; rw [defect] at graph ⊢; linarith [(abs_le.1 (Transport.Seeds.le_reach thin).2.2).2]
  rintro _ ⟨x, h, rfl⟩
  have k (a : Deg H) : scalar Y (l.1 • φ) ∈ Y.all.sec ↑(a + f - a) := sec_congr (scalar_mem Y (deg l l.is_le))
  refine Eq.subst (motive := (· ∈ W)) ((move_mul p (sec_congr m) (k T) x).trans (funext fun c => ?_)) (into ((Submodule.mem_iInf _).1 h s) l)
  rw [commute_scalar]; exact (mul_move p (k a) m x c).symm

end Roofs

end FormsAsCovers.Summit.Products
