import GaussianModel.SteinbergForms.Leaf.Affinoid.Dimension
import GaussianModel.SteinbergForms.Leaf.Affinoid.Generators

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open Rigid
open MvPolynomial (aeval)

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {ι : Type} [Finite ι]

namespace Rigid.Model

variable {S : Type} {𝕜 : Coef} {Y : Set S} {A : Subalgebra 𝕜.int (S → Cl)} (M : Model Y A) {𝒰 : Ultrafilter S}

def centre (m : Y ∈ 𝒰) : Ideal A := RingHom.ker (M.res (l := 𝒰) m)

instance (m : Y ∈ 𝒰) : (M.centre m).IsPrime := RingHom.ker_isPrime _

theorem notMem_centre (m : Y ∈ 𝒰) {a} : a ∉ M.centre m ↔ ∀ᶠ z in 𝒰, ‖a.1 z‖₊ = 1 := red_ne_zero

theorem le_centre (m : Y ∈ 𝒰) : M.small ≤ M.centre m := fun _ h => red_eq_zero.2 (mem_of_superset m (M.mem_small.1 h))

omit [Finite ι] in
theorem free_iff (m : Y ∈ 𝒰) {x : ι → A} : Free (𝒰 : Filter S) (fun i => (x i).1) ↔ ∀ F : MvPolynomial ι ℤ, F.map (Int.castRingHom (ZMod ℓ)) ≠ 0 → aeval x F ∉ M.centre m := by
  have e (z) (F : MvPolynomial ι ℤ) : (aeval x F).1 z = aeval (fun i => (x i).1 z) F := by convert! map_aeval_int (ev A z).toRingHom x F
  simp only [notMem_centre, e, Free]; convert! Iff.rfl

theorem exists_component {q} (m : q ∈ M.small.minimalPrimes) : ∃ h ∉ q, (∀ a ∈ q, h * a ∈ M.small) ∧ ∃ (𝒰 : Ultrafilter S) (m : Y ∈ 𝒰), M.centre m = q := by
  classical
  have := M.noetherian; have p := m.1.1
  obtain ⟨h, i, o⟩ := SetLike.not_le_iff_exists.1 <| (p.inf_le' (f := id) (s := M.small.finite_minimalPrimes_of_isNoetherianRing.toFinset.erase q)).not.2 fun ⟨Q, k, l⟩ => by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at k; exact k.1 (l.antisymm (m.2 k.2.1 l))
  have H (a) (k : a ∈ q) : h * a ∈ M.small := by
    obtain ⟨N, e⟩ := M.small.sInf_minimalPrimes.le (Ideal.mem_sInf.2 fun Q m => show h * a ∈ Q from (eq_or_ne Q q).elim (· ▸ q.mul_mem_left h k)
      fun e => Q.mul_mem_right a (Finset.inf_le (f := id) (b := Q) (by simpa [e]) i))
    exact M.mem_small.2 fun z m => lt_of_pow_lt_pow_left₀ N zero_le (by simpa using M.mem_small.1 e z m)
  let U (a : q.primeCompl) := {z ∈ Y | 1 ≤ ‖a.1.1 z‖₊}
  have L (a b) : 𝓟 (U (a * b)) ≤ 𝓟 (U a) := principal_mono.2 fun z ⟨m, l⟩ => ⟨m, l.trans ((nnnorm_mul_le ..).trans (mul_le_of_le_one_right' (M.le b.1.2 z m)))⟩
  have := iInf_neBot_of_directed' (f := (𝓟 <| U ·)) (fun a b => ⟨a * b, L a b, mul_comm b a ▸ L b a⟩) fun a =>
    principal_neBot_iff.2 (by simpa [M.mem_small, Set.Nonempty, U] using mt (m.1.2 ·) a.2)
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (⨅ a, 𝓟 (U a))
  have l (a) : ∀ᶠ z in 𝒰, z ∈ U a := le_principal_iff.1 (le_iInf_iff.1 l a)
  have y : Y ∈ 𝒰 := (l 1).mono fun _ => And.left
  have k : M.centre y ≤ q := fun a => not_imp_not.1 fun o => (M.notMem_centre y).2 ((l ⟨a, o⟩).mono fun z m => (M.le a.2 z m.1).antisymm m.2)
  exact ⟨h, o, H, 𝒰, y, k.antisymm (m.2 ⟨inferInstance, M.le_centre y⟩ k)⟩

theorem exists_free (m : Y ∈ 𝒰) {h} (o : h ∉ M.centre m) (H : ∀ a ∈ M.centre m, h * a ∈ M.small)
    (T : ∀ a ∈ A, ∀ z ∈ Y, a z ≠ 0 → ∃ y : ι → A, ∀ F : MvPolynomial ι 𝕜.int, (∀ z ∈ Y, a z ≠ 0 → aeval (fun i => (y i).1 z) F = 0) → F = 0) :
    ∃ x : ι → A, Free (𝒰 : Filter S) fun i => (x i).1 := by
  have := M.finiteType
  let π := Ideal.Quotient.mkₐ 𝕜.int (null Y A)
  let φ : A ⧸ null Y A →+* Res (𝒰 : Filter S) := Ideal.Quotient.lift (S := Res (𝒰 : Filter S)) (null Y A) (M.res (l := (𝒰 : Filter S)) m) fun _ h => M.le_centre m (M.null_le h)
  let q := RingHom.ker φ
  have : q.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨x, k⟩ := exists_independent (R := 𝕜.int) (A := A ⧸ null Y A) (ι := ι) q (M.le_centre m M.ell_mem) (h := π h) o
    (fun Q p l n => Ideal.Quotient.mk_surjective.forall.2 fun a m => ((p.comap π).mem_or_mem ((p.comap π).radical_le_iff.2
      (sup_le (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) ((Ideal.span_singleton_le_iff_mem _).2 l)) (M.small_le (H a m)))).resolve_left n) <|
    Ideal.Quotient.mk_surjective.forall.2 fun a n => by
      obtain ⟨z, m, p⟩ : ∃ z ∈ Y, a.1 z ≠ 0 := by simpa using mt (M.le_centre m <| M.null_le ·) n
      obtain ⟨y, k⟩ := T a a.2 z m p
      refine ⟨(π <| y ·), fun F N e => k F fun z m p => (MvPolynomial.comp_aeval_apply y (ev A z) F).symm.trans ?_⟩
      rw [← MvPolynomial.comp_aeval_apply] at e
      simpa [p] using mem_null.1 ((Ideal.Quotient.eq_zero_iff_mem (a := a ^ N * aeval y F)).1 e) z m
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left x
  exact ⟨x, (M.free_iff m).2 fun F p e => k F p (by convert! show π (aeval x F) ∈ q from e; convert! (map_aeval_int (E := A ⧸ null Y A) π.toRingHom x F).symm)⟩

end Rigid.Model

variable {n : ℕ} {s : Stage} {Y : Set (Pt n)} {T U : Set (Pt n → Cl)} {f u : Pt n → Cl} {t g : ι → Pt n → Cl}

variable (Y T) in
def Proper : Prop := ∀ f, Analytic Y f → (∀ z ∈ Y, ‖f z‖₊ ≤ 1) → Over Y T f

theorem Proper.trans (h : Proper Y T) (k : ∀ t ∈ T, Over Y U t) : Proper Y U := fun f a b => (h f a b).trans k

variable [NeZero n]

theorem Bounded.exists_proper (h : Bounded Y) : ∃ W T, Affinoid W ∧ Y ⊆ W ∧ Proper W T ∧ ∀ t ∈ T, ∀ z ∈ Y, ‖t z‖₊ < 1 :=
  h.exists_spans.imp fun _ ⟨h, l, k⟩ => ⟨{t | ∀ z ∈ Y, ‖t z‖₊ < 1}, h, l, fun _ a b =>
    let ⟨_, a, _, _, _, k, l⟩ := (a.eventually.and k).exists; (k.isOver a b).mono (Set.range_subset_iff.2 l), fun _ => id⟩

theorem Proper.sep (k : Proper Y T) (h : Affinoid Y) (a : Analytic Y f) (b : ∀ i, Analytic Y (g i)) {c : ℝ≥0} (p : 0 < c)
    (l : ∀ z ∈ Y, (∀ i, ‖g i z‖₊ ≤ ‖f z‖₊) → c ≤ ‖f z‖₊) : Proper {z ∈ Y | ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊} (T ∪ .range (g · / f)) := fun u x y => by
  obtain ⟨s, ⟨h, x⟩, a, b⟩ := ((h.eventually.and x.eventually).and (a.eventually.and (eventually_all.2 fun i => (b i).eventually))).exists
  obtain ⟨⟨_, M⟩, _, _, t, S⟩ := And.intro h.exists_model h.exists_spans
  obtain ⟨N, o⟩ := NNReal.exists_pow_lt_of_lt_one p inv_ell_lt
  have o (z) (m : z ∈ Y) (k : ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊) : ‖(ℓ ^ N : Cl)‖₊ < ‖f z‖₊ := by simpa using o.trans_le (l z m k)
  refine ((S.sep_of_model M (g := (Option.elim · (fun _ => ℓ ^ N) g)) a (Option.rec (.const (pow_mem (natCast_mem ..) N)) b) (pow_pos inv_ell_pos N)
    (fun _ _ => .inr ⟨none, by simp⟩) (Set.sep_ext_iff.2 fun z m => ⟨fun k => Option.rec (o z m k).le k, fun k i => k (some i)⟩)).isOver x y).trans ?_
  rintro _ ⟨(_ | i) | j, rfl⟩
  · exact .of_lt fun z m => (nnnorm_div ..).trans_lt ((div_lt_one (o z m.1 m.2).pos).2 (o z m.1 m.2))
  · exact .of_mem (.inr ⟨i, rfl⟩) fun z m => (nnnorm_div ..).trans_le (div_le_one_of_le₀ (m.2 i) zero_le)
  · exact ((k _ ⟨s, S.1 j⟩ (S.2 j)).subset (Set.sep_subset ..)).mono Set.subset_union_left

theorem Stage.Model.thick {A} (M : s.Model Y A) (h : s.Affinoid Y) : ∀ a ∈ A, ∀ z ∈ Y, a z ≠ 0 →
    ∃ y : Fin (2 * n - 1) → A, ∀ F : MvPolynomial _ s.1.int, (∀ z ∈ Y, a z ≠ 0 → aeval (fun i => (y i).1 z) F = 0) → F = 0 := fun a i z m o => by
  obtain ⟨c, q, P⟩ := h.1.exists_pivot
  obtain ⟨p, -, l⟩ := P z m
  obtain ⟨r, d⟩ := ((h.affinoid.sep ⟨s, mem_ring.1 (M.le_ring i)⟩ (fun _ : Unit => (analytic Y).algebraMap_mem (a z)) (nnnorm_pos.2 o) fun _ _ h => h ()).eventually_isDisc 0 q).exists
  have d := d z ⟨m, fun _ => le_rfl⟩ p l
  choose g i e using fun k => M.log (cross p k).1.1 (cross p k).1.2
  obtain ⟨N, i⟩ := (eventually_all.2 fun k => eventually_frac (i k)).exists
  refine ⟨fun k => ⟨_, i k⟩, fun F H => MvPolynomial.map_injective (algebraMap _ Cl) Subtype.val_injective <|
    MvPolynomial.funext_set (fun k => (fun x => ℓ ^ N * (z.coord p k + x)) '' {x | ‖x‖₊ < r})
      (fun _ => (infinite_of_mem_nhds 0 (eventually_nnnorm_lt d.pos)).image fun _ _ _ _ => by simp) fun y m => ?_⟩
  choose x b E using fun k => m k trivial
  have b := pi_nnnorm_le_iff.2 fun k => le_of_lt (b k)
  have m := d.mem x b
  rw [map_zero, map_zero, MvPolynomial.eval_map, ← H _ m.1 (ne_of_le (nnnorm_pos.2 o) (m.2 ())), MvPolynomial.aeval_def]
  congr 1; ext k; exact (E k).symm.trans (congrArg (_ * ·) ((e k _ m.1).trans (congrFun (Shtuka.coord_move (b.trans_lt d.lt)) k)).symm)

theorem Proper.shilov_exists_max_at_free_vertex (k : Proper Y T) (h : Affinoid Y) (a : Analytic Y f) (p : Y.Nonempty) :
    ∃ (𝒰 : Ultrafilter (Pt n)) (t : Fin (2 * n - 1) → Pt n → Cl), (∀ i, t i ∈ T) ∧ Free (𝒰 : Filter _) t ∧ ∀ᶠ y in 𝒰, y ∈ Y ∧ ∀ z ∈ Y, ‖f z‖₊ ≤ ‖f y‖₊ := by
  obtain ⟨s, h, a⟩ := (h.eventually.and a.eventually).exists
  obtain ⟨A, M, d⟩ := h.exists_normal
  obtain ⟨u, i, b, ⟨z, m, o⟩, H⟩ := M.exists_peak (M.mem.2 a) p
  obtain ⟨v, i, e⟩ := (d u ⟨M.mem.1 i, b⟩).2 _ inv_ell_pos
  have e (z m) := lt_iff ((e z m).trans_lt inv_ell_lt)
  obtain ⟨q, c, l⟩ := Ideal.exists_minimalPrimes_le (M.le_centre (Ultrafilter.mem_pure.2 m))
  obtain ⟨w, n, K, 𝒰, y, rfl⟩ := M.exists_component c
  obtain ⟨x, F⟩ := M.exists_free y n K (M.thick h)
  obtain ⟨t, i, F⟩ := exchange (s := red _ '' {t | t.1 ∈ T}) ((free_iff (x := fun i => ⟨(x i).1, mem_of_superset y (M.le (x i).2)⟩)).1 F) fun j =>
    (Over.isIntegral (k _ ⟨s, Stage.mem_ring.1 (M.le_ring (x j).2)⟩ (M.le (x j).2)) y fun t m =>
      isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin (Set.mem_image_of_mem _ m)⟩ : Algebra.adjoin (ZMod ℓ) (red (𝒰 : Filter _) '' {t | t.1 ∈ T})))).isAlgebraic
  choose w j E using i
  refine ⟨𝒰, _, j, free_iff.2 (by simpa only [E]), ?_⟩
  filter_upwards [y, (M.notMem_centre y (a := ⟨v, i⟩)).1 fun i => ((e z m).2 (red_eq_zero.1 (l i))).not_ge o] with z m o using ⟨m, H z m (not_lt.1 (mt (e z m).1 o.not_lt))⟩

end SteinbergForms.Leaf
