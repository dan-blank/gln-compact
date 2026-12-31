import Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.FrobeniusKernelOrder
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension
variable {κ : Type} [Field κ] {g : ℕ} {X Y : AbS κ g} {T : Type} [CommRing T] [Algebra κ T]
  {σ : κ →+* κ} {gA : Y.A ⟶ X.A} {Q : ℕ} {F : Hom X Y}
theorem frob_ex {p : ℕ} (hp : p.Prime) (hl : (p : κ) = 0) (T : Type) [CommRing T] [Algebra κ T] :
    ∃ σ' : T →+* T, ∀ y, σ' y = y ^ p := by
  rcases subsingleton_or_nontrivial T with h | h
  · exact ⟨RingHom.id T, fun _ => Subsingleton.elim _ _⟩
  · have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).2 hl
    have := charP_of_injective_algebraMap (algebraMap κ T).injective p
    have := Fact.mk hp
    exact ⟨frobenius T p, fun y => frobenius_def _ y⟩
theorem frob_iff (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (h : ∀ y, σ' y = y ^ Q) (x : X.P T) :
    Hom.app F _ x = 0 ↔ spm σ' ≫ x.1 = spm σ' ≫ (0 : X.P T).1 := by
  rw [← hF T σ' x h, ← hF T σ' 0 h, map_zero]
  refine ⟨fun e => by rw [e], fun e => Subtype.ext (bc.pb.hom_ext e ?_)⟩
  rw [(Hom.app F _ x).2, (0 : Y.P T).2]
theorem frob_tau (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (h : ∀ y, σ' y = y ^ Q)
    (d : X.Lie) (I : Ideal T) (hI : I * I = ⊥) (hker : ∀ t ∈ I, σ' t = 0) (z : I ⊗[κ] d.V) :
    Hom.app F _ (d.τ T I hI z) = 0 := by
  rw [frob_iff bc hF h]
  have e1 : spm σ' = spm (Ideal.Quotient.lift I σ' hker) ≫ spm (Ideal.Quotient.mk I) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
  have e2 : spm (Ideal.Quotient.mk I) ≫ (d.τ T I hI z).1 = spm (Ideal.Quotient.mk I) ≫ (0 : X.P T).1 := by
    change (P.map X (Ideal.Quotient.mkₐ κ I) (d.τ T I hI z)).1 = (P.map X (Ideal.Quotient.mkₐ κ I) 0).1
    rw [(d.range T I hI _).1 ⟨z, rfl⟩, map_zero]
  rw [e1, Category.assoc, Category.assoc, e2]
theorem rep_inj {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] {x₀ : X.P A} (r : Rep X S A x₀)
    {T : Type} [CommRing T] (f f' : A →+* T) (hc : ∀ a, f' (algebraMap κ A a) = f (algebraMap κ A a))
    (e : spm f ≫ x₀.1 = spm f' ≫ x₀.1) : f = f' := by
  let := (f.comp (algebraMap κ A)).toAlgebra
  exact congrArg AlgHom.toRingHom (r.inj (h := ⟨f, fun _ => rfl⟩) (h' := ⟨f', hc⟩) (Subtype.ext e))
theorem frob_rep (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (hσ : ∀ y, σ' y = y ^ Q)
    {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] {x₀ : X.P A} (r : Rep X S A x₀) {ε : A →ₐ[κ] κ}
    (hε : P.map X ε x₀ = 0) (h : A →ₐ[κ] T) :
    Hom.app F _ (P.map X h x₀) = 0 → ∀ u, ε u = 0 → h u ^ Q = 0 := by
  have h0 : P.map X ((Algebra.ofId κ T).comp ε) x₀ = 0 := by rw [← map_map, hε, map_zero]
  have hh : ∀ h : A →ₐ[κ] T, spm σ' ≫ (P.map X h x₀).1 = spm (σ'.comp h.toRingHom) ≫ x₀.1 := fun h => by
    change spm σ' ≫ spm h.toRingHom ≫ x₀.1 = _
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  rw [frob_iff bc hF hσ, ← h0, hh, hh]
  intro e u hu
  have := DFunLike.congr_fun (rep_inj r _ _ (by simp) e) u
  rw [← hσ]
  simpa [hu] using this
end IwahoriModel.FrobeniusKernelOrder
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace FrobeniusKernelOrder
open UnitaryShimuraModels.FiniteAlgebraDimension DifferentialTangentAction
variable {κ : Type} [Field κ] {g : ℕ} {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W)
theorem primaryAt_sub_algebraPoint (X : AbelianSchemeWithAction O κ g) (w : W) {T : Type} [CommRing T] [Algebra κ T] {x y : X.X.P T}
    (hx : L.IsPrimaryPoint X w x) (hy : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨n', h1', h2'⟩ := hy
  refine ⟨n + n', ?_, ?_⟩
  · have ex' : L.l ^ (n + n') • x = 0 := by rw [add_comm, pow_add, mul_smul, h1, smul_zero]
    have ey' : L.l ^ (n + n') • y = 0 := by rw [pow_add, mul_smul, h1', smul_zero]
    rw [smul_sub, ex', ey', sub_self]
  · have ex : ∀ z : X.X.P T, orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) z =
        orderActionOnPoints X.i ((1 - L.e w) ^ n') (orderActionOnPoints X.i ((1 - L.e w) ^ n) z) := fun z => by
      rw [← OrderActionQuasiInverse.pt_mul, ← pow_add, add_comm]
    have ey : orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) y =
        orderActionOnPoints X.i ((1 - L.e w) ^ n) (orderActionOnPoints X.i ((1 - L.e w) ^ n') y) := by
      rw [← OrderActionQuasiInverse.pt_mul, ← pow_add]
    simp only [orderActionOnPoints] at ex ey h2 h2' ⊢
    rw [map_sub, ex, ey, h2, h2', map_zero, map_zero, sub_self]
theorem kernelAt_isGrp (X : AbelianSchemeWithAction O κ g) (w : W) {Y : AbS κ g} (f : Hom X.X Y) : (L.KernelAtPlace w f).IsGrp := fun T _ _ =>
  ⟨⟨map_zero _, 0, by simp, by simp [orderActionOnPoints]⟩, fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_self],
    primaryAt_sub_algebraPoint L X w hx.2 hy.2⟩⟩
theorem ker_grp {X : AbS κ g} {S : PointSubfunctor X} (hS : S.IsGrp) {g' : ℕ} {Y : AbS κ g'} (h : Hom X Y) :
    (S.ker h).IsGrp := fun T _ _ =>
  ⟨⟨(hS T).1, map_zero _⟩, fun x y hx hy => ⟨(hS T).2 x y hx.1 hy.1, by rw [map_sub, hx.2, hy.2, sub_self]⟩⟩
variable (hl : (L.l : κ) = 0)
include hl
theorem frobenius_apply_tangentVector_eq_zero {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie) (v : d.V) : Hom.app τ.F _ (tv d v) = 0 := by
  obtain ⟨σ', hσ'⟩ := frob_ex L.prime hl (DualNumber κ)
  refine frob_tau τ.bc τ.frob (σ' := σ') (fun y => by rw [pow_one]; exact hσ' y) d (_root_.UnitaryShimuraModels.FiniteAlgebraDimension.dualNumberEpsIdeal κ) _root_.UnitaryShimuraModels.FiniteAlgebraDimension.dualNumberEpsIdeal_mul_self₂
    (fun t ht => ?_) _
  have h2 : t * t = 0 := by
    have := Ideal.mul_mem_mul ht ht
    rwa [_root_.UnitaryShimuraModels.FiniteAlgebraDimension.dualNumberEpsIdeal_mul_self₂, Ideal.mem_bot] at this
  rw [hσ', ← Nat.sub_add_cancel L.prime.two_le, pow_add, pow_two, h2, mul_zero]
theorem tangent_in_kernelAt_frobenius {X X' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie) (w : W) {v : d.V} (hv : v ∈ L.LieAlgebraPart w X d) :
    TanIn d (L.KernelAtPlace w τ.F) v := by
  refine (mem_tangentKernelAt_iff L hl X d τ.F w v).1 (Submodule.mem_inf.2 ⟨hv, ?_⟩)
  refine (Submodule.mem_iInf _).2 fun d' => (Submodule.mem_iInf _).2 fun D => (Submodule.mem_iInf _).2 fun hD => ?_
  exact tangentVector_injective d' (by rw [← app_tv_eq_tv_of_isD hD, frobenius_apply_tangentVector_eq_zero L hl τ d v, map_zero])
theorem degreeAt_frobenius_eq_finrank_lie [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (tl : IwahoriModel.ModuliPoints.TanLow)
    (w : W) (X X' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie) :
    L.HasKernelDegreeAtPlace w τ.F (Module.finrank κ (L.LieAlgebraPart w X d)) := by
  have hQ : IsLinearQuasiInvertible τ.F := ((tw O W L g κ hl).2.2 1 X X' τ).1
  obtain ⟨⟨dd, hdd⟩, -⟩ := dg O W L g κ w X X' X τ.F hQ
  obtain ⟨A, _, _, x₀, _, hA, r⟩ := ord_rep (S := L.KernelAtPlace w τ.F) hdd
  have h0 : L.KernelAtPlace w τ.F κ 0 := ((kernelAt_isGrp L X w τ.F) κ).1
  obtain ⟨ε, hε⟩ := r.ex h0
  obtain ⟨σ', hσ'⟩ := frob_ex L.prime hl A
  have hσ1 : ∀ y, σ' y = y ^ L.l ^ 1 := fun y => by rw [pow_one]; exact hσ' y
  have hq : ∀ u, ε u = 0 → u ^ L.l = 0 := fun u hu => by
    have := frob_rep τ.bc τ.frob hσ1 r hε (AlgHom.id κ A) (by rw [map_id]; exact r.self.1) u hu
    simpa using this
  have hU : ∀ v, L.KernelAtPlace w τ.F (DualNumber κ) (tv d v) → v ∈ L.LieAlgebraPart w X d := fun v hv =>
    (mem_lieAlgebraPart_iff L hl X d w (actionDifferential X.i d) (isDifferential_actionDifferential X.i d) v).2 ((primary_tangentVector_iff L hl X d w v).1 hv.2)
  have hup := MiddleDegreeVanishing.DualNumberTangentRankBound.upper d r ε hε L.prime.pos hq _ hU
  let bs := Module.finBasis κ (L.LieAlgebraPart w X d)
  have hli : LinearIndependent κ (fun i => (bs i : d.V)) :=
    bs.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hlow := tl κ L.l g _ _ X.X d (L.KernelAtPlace w τ.F) (fun i => (bs i : d.V)) L.prime hl (kernelAt_isGrp L X w τ.F) hdd
    hli (fun i => tangent_in_kernelAt_frobenius L hl τ d w (bs i).2)
  rw [hA] at hup
  have h1 := L.prime.one_lt
  have : dd = Module.finrank κ (L.LieAlgebraPart w X d) :=
    le_antisymm ((Nat.pow_le_pow_iff_right h1).1 hup) ((Nat.pow_le_pow_iff_right h1).1 hlow)
  rw [← this]; exact hdd
end FrobeniusKernelOrder
end IwahoriModel
namespace IwahoriModel.FrobeniusKernelOrder
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension DifferentialTangentAction
variable {κ : Type} [Field κ] {g : ℕ} {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) (hl : (L.l : κ) = 0)
include hl
theorem mem_tangentKernel_iff_derivative_eq_zero {X : AbelianSchemeWithAction O κ g} {Y : AbS κ g} (d : X.X.Lie) (h : Hom X.X Y) (w : W) {v : d.V} :
    v ∈ L.TangentKernelAt w X d h ↔ v ∈ L.LieAlgebraPart w X d ∧ ∀ (d' : Y.Lie) (D : d.V →ₗ[κ] d'.V), Lie.IsDifferentialOf d d' h D → D v = 0 := by
  simp only [SplitPlaceIdempotents.TangentKernelAt, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
theorem tangentKernel_eq_lie_of_frobenius_dvdAt {X X' Y : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie) (w : W) (h : Hom X.X Y.X)
    (hdv : L.DividesAtPlace w τ.F h) : L.TangentKernelAt w X d h = L.LieAlgebraPart w X d := by
  refine le_antisymm inf_le_left fun v hv => (mem_tangentKernel_iff_derivative_eq_zero L hl d h w).2 ⟨hv, fun d' D hD => tangentVector_injective d' ?_⟩
  obtain ⟨b, ρ, hb, hc⟩ := hdv
  obtain ⟨c, hc0, hcb⟩ := proj_unit L hl (actionDifferential X.i d) hb
  have hP := (mem_lieAlgebraPart_iff L hl X d w (actionDifferential X.i d) (isDifferential_actionDifferential X.i d) v).1 hv
  have hv' : actionDifferential X.i d b (c⁻¹ • v) = v := by
    rw [map_smul, ← hP, ← Module.End.mul_apply, hcb, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]
  rw [map_zero, ← app_tv_eq_tv_of_isD hD, ← hv', ← act_tangentVector₂, orderActionOnPoints, ← Hom.comp_app, hc, Hom.comp_app, frobenius_apply_tangentVector_eq_zero L hl τ d, map_zero]
theorem action_eq_self_of_pow_smul_eq_zero {X : AbelianSchemeWithAction O κ g} (w : W) {b b' b'' : O} {n : ℕ}
    (hb1 : b - 1 = (L.l : O) ^ (n + 1) * b' + (1 - L.e w) ^ (n + 1) * b'') {T : Type} [CommRing T] [Algebra κ T]
    {x : X.X.P T} (hn1 : L.l ^ n • x = 0) (hn2 : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) : orderActionOnPoints X.i b x = x := by
  have hb : b = 1 + ((b' * (L.l : O)) * ((L.l ^ n : ℕ) : O) + (b'' * (1 - L.e w)) * (1 - L.e w) ^ n) := by
    push_cast; linear_combination hb1
  have t1 : orderActionOnPoints X.i ((L.l ^ n : ℕ) : O) x = 0 := by rw [OrderActionQuasiInverse.pt_nat, hn1]
  rw [hb, OrderActionQuasiInverse.pt_add, OrderActionQuasiInverse.pt_one, OrderActionQuasiInverse.pt_add, OrderActionQuasiInverse.pt_mul X.i (b' * (L.l : O)) _ x,
    OrderActionQuasiInverse.pt_mul X.i (b'' * (1 - L.e w)) _ x, t1, hn2]
  simp [orderActionOnPoints]
theorem dif_b {V : Type} [AddCommGroup V] [Module κ V] (D : O →+* Module.End κ V) (w : W) {b b' b'' : O} (n : ℕ)
    (hb1 : b - 1 = (L.l : O) ^ (n + 1) * b' + (1 - L.e w) ^ (n + 1) * b'')
    (hbu : ∀ u, u ≠ w → ∃ b₁ b₂, b = (L.l : O) ^ (n + 1) * b₁ + (1 - L.e u) ^ (n + 1) * b₂) :
    D b = D (L.e w) := by
  have key : ∀ u (b₁ b₂ : O), D ((L.l : O) ^ (n + 1) * b₁ * L.e u + (1 - L.e u) ^ (n + 1) * L.e u * b₂) = 0 := by
    intro u b₁ b₂
    have hi : IsIdempotentElem (D (L.e u)) := proj_idem L hl D u
    have e1 : (L.l : O) ^ (n + 1) * b₁ * L.e u = (L.l : O) * ((L.l : O) ^ n * b₁ * L.e u) := by ring
    have e2 : D ((1 - L.e u) ^ (n + 1) * L.e u * b₂) = 0 := by
      rw [map_mul, map_mul, map_pow, map_sub, map_one, hi.one_sub.pow_succ_eq n, sub_mul, one_mul, hi.eq, sub_self,
        zero_mul]
    rw [map_add, e1, differential_prime_mul_eq_zero L hl D, e2, add_zero]
  have hu : ∀ u, u ≠ w → D b * D (L.e u) = 0 := by
    intro u hu
    obtain ⟨b₁, b₂, h⟩ := hbu u hu
    rw [← map_mul, h, show ((L.l : O) ^ (n + 1) * b₁ + (1 - L.e u) ^ (n + 1) * b₂) * L.e u =
      (L.l : O) ^ (n + 1) * b₁ * L.e u + (1 - L.e u) ^ (n + 1) * L.e u * b₂ by ring, key]
  have hw : D b * D (L.e w) = D (L.e w) := by
    rw [← map_mul, show b * L.e w = L.e w + ((L.l : O) ^ (n + 1) * b' * L.e w + (1 - L.e w) ^ (n + 1) * L.e w * b'')
      by linear_combination (L.e w) * hb1, map_add, key, add_zero]
  calc D b = D b * ∑ u, D (L.e u) := by rw [proj_sum L hl D, mul_one]
    _ = D b * D (L.e w) := by rw [Finset.mul_sum, Finset.sum_eq_single w (fun u _ h => hu u h) (by simp)]
    _ = _ := hw
theorem frobenius_dvdAt_of_tangentKernel_eq_lie [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [IsAlgClosed κ] (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus)
    (tw : TwCalc) (fs : FinSub) (tl : IwahoriModel.ModuliPoints.TanLow) (w : W) {X X' Y : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ 1 X X') (d : X.X.Lie)
    (h : Hom X.X Y.X) (hlin : IsOrderLinearHom X.i Y.i h) (heq : L.TangentKernelAt w X d h = L.LieAlgebraPart w X d) : L.DividesAtPlace w τ.F h := by
  have hQ : IsLinearQuasiInvertible τ.F := ((tw O W L g κ hl).2.2 1 X X' τ).1
  rw [((dv O W L g κ).2.2.2.2.2 w X X' Y τ.F h hQ hlin).1]
  have hdg := _root_.IwahoriModel.FrobeniusKernelOrder.degreeAt_frobenius_eq_finrank_lie L hl dg tw tl w X X' τ d
  obtain ⟨A, _, _, x₀, _, hA, r⟩ := ord_rep (S := L.KernelAtPlace w τ.F) hdg
  obtain ⟨d'⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y.X).1
  obtain ⟨Dh, hDh⟩ := exists_isDifferential₂ d d' h
  have hz : ∀ v, Dh (actionDifferential X.i d (L.e w) v) = 0 := fun v => by
    have hv : actionDifferential X.i d (L.e w) v ∈ L.LieAlgebraPart w X d := by
      rw [lieAlgebraPart_eq_range L X d w _ (isDifferential_actionDifferential X.i d)]; exact ⟨v, rfl⟩
    rw [← heq] at hv
    exact ((mem_tangentKernel_iff_derivative_eq_zero L hl d h w).1 hv).2 d' Dh hDh
  intro T _ _ x hx
  obtain ⟨hFx, hPr⟩ := hx
  refine ⟨?_, hPr⟩
  obtain ⟨n, hn1, hn2⟩ := hPr
  obtain ⟨b, -, ⟨b', b'', hb1⟩, hbu⟩ := ((dv O W L g κ).1 w).2.2.2.2.2.2 (n + 1)
  have hD'' : Lie.IsDifferentialOf d d' (Hom.comp h (End.h (X.i b))) 0 := by
    have := _root_.IwahoriModel.DifferentialTangentAction.isDifferential_comp₃ (isDifferential_actionDifferential X.i d b) hDh
    rwa [dif_b L hl (actionDifferential X.i d) w n hb1 hbu, show Dh ∘ₗ actionDifferential X.i d (L.e w) = 0 from LinearMap.ext hz] at this
  let bs := Module.finBasis κ (L.LieAlgebraPart w X d)
  have hli : LinearIndependent κ (fun i => (bs i : d.V)) :=
    bs.linearIndependent.map' _ (Submodule.ker_subtype _)
  obtain ⟨n', hn', hord'⟩ := (fs κ g X.X d (L.KernelAtPlace w τ.F) _ hdg).1 g Y.X (Hom.comp h (End.h (X.i b)))
  have hlow := tl κ L.l g n' _ X.X d ((L.KernelAtPlace w τ.F).ker (Hom.comp h (End.h (X.i b)))) (fun i => (bs i : d.V))
    L.prime hl (ker_grp (kernelAt_isGrp L X w τ.F) _) hord' hli (fun i hh =>
      ⟨tangent_in_kernelAt_frobenius L hl τ d w (bs i).2 hh, by rw [tan_eq, app_tv_eq_tv_of_isD hD'', LinearMap.zero_apply, map_zero]⟩)
  obtain ⟨B, _, _, y₀, _, hB, r'⟩ := ord_rep hord'
  have hx' := r.le_of_rank r' (r'.self).1 (by rw [hA, hB]; exact le_antisymm hlow hn') ⟨hFx, n, hn1, hn2⟩
  rw [← action_eq_self_of_pow_smul_eq_zero L hl w hb1 hn1 hn2, orderActionOnPoints, ← Hom.comp_app]
  exact hx'.2
end IwahoriModel.FrobeniusKernelOrder
namespace IwahoriModel
open DifferentialTangentAction FrobeniusKernelOrder
theorem derivativeZero_of_tangent_lower_bound (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (fs : FinSub) (tl : IwahoriModel.ModuliPoints.TanLow) : ZeroDifferentialFrobeniusDegree := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w X X' τ d
  exact ⟨_root_.IwahoriModel.FrobeniusKernelOrder.degreeAt_frobenius_eq_finrank_lie L hl dg tw tl w X X' τ d, fun Y h hlin => ⟨fun v => mem_tangentKernelAt_iff L hl X d h w v,
    ⟨tangentKernel_eq_lie_of_frobenius_dvdAt L hl τ d w h, frobenius_dvdAt_of_tangentKernel_eq_lie L hl dv dg tw fs tl w τ d h hlin⟩⟩,
    fun D hD => ⟨lieAlgebraPart_eq_range L X d w D hD, fun v => mem_lieAlgebraPart_iff L hl X d w D hD v⟩⟩
theorem derivativeZero_of_placeCalculi (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (fs : FinSub) : ZeroDifferentialFrobeniusDegree :=
  derivativeZero_of_tangent_lower_bound dv dg tw fs IwahoriModel.ModuliPoints.tangent_lower_bound_holds
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
namespace FrobeniusTypeIsogeny
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyAtPlaceCancellation
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {u w : W}

theorem eqv_trans {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X}
    (h : L.Eqv u f₁ f₂) (h' : L.Eqv u f₂ f₃) : L.Eqv u f₁ f₃ :=
  ⟨dividesAt_trans L h.1 h'.1, dividesAt_trans L h'.2 h.2⟩
theorem eqv_symm {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h : L.Eqv u f₁ f₂) : L.Eqv u f₂ f₁ :=
  ⟨h.2, h.1⟩
theorem eqv_pre {X Y Y₁ Y₂ : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {g₁ : Hom Y.X Y₁.X} {g₂ : Hom Y.X Y₂.X} (hf : IsOrderLinearHom X.i Y.i f)
    (h : L.Eqv u g₁ g₂) : L.Eqv u (Hom.comp g₁ f) (Hom.comp g₂ f) :=
  ⟨dividesAt_comp_right L hf h.1, dividesAt_comp_right L hf h.2⟩
theorem eqv_smul {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {n : ℕ} (hn : 0 < n)
    (h : L.Eqv u f₁ f₂) : L.Eqv u (n • f₁) (n • f₂) :=
  ⟨(dividesAt_nsmul_iff L hn).2 h.1, (dividesAt_nsmul_iff L hn).2 h.2⟩
theorem dvdAt_comp_of_dvdAt {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (k : Hom Y₂.X Y₃.X)
    (h : L.DividesAtPlace u f₁ f₂) : L.DividesAtPlace u f₁ (Hom.comp k f₂) := by
  obtain ⟨b, ρ, hU, he⟩ := h
  exact ⟨b, Hom.comp k ρ, hU, by rw [Hom.comp_assoc, he, Hom.comp_assoc]⟩
theorem dvdAt_comp_self {X Y Y₁ : AbelianSchemeWithAction O R g} (f : Hom X.X Y.X) (k : Hom Y.X Y₁.X) : L.DividesAtPlace u f (Hom.comp k f) :=
  dvdAt_comp_of_dvdAt k (dividesAt_refl L u f)

end FrobeniusTypeIsogeny

end IwahoriModel
end
end
