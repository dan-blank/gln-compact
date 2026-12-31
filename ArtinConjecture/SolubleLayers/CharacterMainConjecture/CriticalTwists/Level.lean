import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Main

noncomputable section
namespace ArtinSoluble.C.Crit
open Mix Wt0 Iwasawa System Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
  {fr' : Frame t.bar K} {u u' : (GQ → ℤ) → ℂ_[p]} {T₀ T₀' : Set (Place p)}

theorem exists_seq (K : LimitField p) (w : Place p) : ∃ v, Place.ofSeq p v ∈ w.prime K ∧ True := by simpa using Z.exists_ofSeq_mem_prime K w

section
variable {u₀ : 𝕌 p} {F Δ : ∀ T, fr.Form T W} {d : ∀ T, Iwasawa W (Cl K.toSubgroup T)}

theorem ascend (E : Setup S W fr u₀) (hΔ : AllXi Δ) (hF : IsZ S u₀ F d) (hT : IsLevel K T) (k : S ⊆ T) (h : IsPt T χ) (fin : IsOfFinOrder χ)
    (hw : w ∉ T) (nd : ¬ w.IsDeep K) (e : HasEq True χ (F T) (d T • Δ T)) :
    HasEq True χ (F (T ∪ w.prime K)) (d (T ∪ w.prime K) • Δ (T ∪ w.prime K)) := by
  have hU := hT.union (w.isPrimeSet_prime K)
  have le : T ⊆ T ∪ w.prime K := Set.subset_union_left
  have := zpFinite hT
  have := zpFinite hU
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  obtain ⟨u, hu, e1⟩ := hF.normed T hT k w hw ⟨φ, hφ.mem⟩ hφ
  obtain ⟨v, hv, e2⟩ := hΔ.normed E.H E.le E.wide T hT k w hw ⟨φ, hφ.mem⟩ hφ
  obtain ⟨r, rfl⟩ := hv.dvd (a := u)
  obtain ⟨μ, m, un, root⟩ := e
  obtain ⟨ν, eν, -, mν⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := (lower K.toSubgroup W le).toRingHom)
    (Polynomial.map_surjective _ (lower_surjective hU hT le) _) ((Polynomial.monic_scaleRoots_iff r).2 (m.map (.id _)))
  have : IsLocalHom (lower K.toSubgroup W le).toRingHom := local_push _
  obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hU (k.trans le) (pt_mono h le) fin
  have h1 := hF.form _ hU (k.trans le)
  have h2 := isForm_smul (E.form hΔ hU (k.trans le)) (d _)
  refine ⟨ν, mν, fun _ => this.1 _ ?_, G.root h1 h2 (G.hm_tw_eq_zero_of_forall (x := 1) h1 h2 (by simp) fun ψ c a br _ => ?_)⟩
  · rw [← Polynomial.coeff_map, eν, Polynomial.map_id, Polynomial.coeff_scaleRoots]; exact (un trivial).mul ((isUnit_of_mul_isUnit_right hu).pow _)
  have eq : ∀ g, IsOfFinOrder (toCl _ T g) → ψ g = χ g := fun g f => br.eq g (by
    obtain ⟨n, n0, f⟩ := f.exists_pow_eq_one
    let π := Cl.map (le_refl K.toSubgroup) (Set.diff_subset (s := T ∪ w.prime K) (t := w.prime K))
    have : Finite π.toMonoidHom.ker := finite_ker hU (fun e => hw (hT.pPlaces_subset e)) nd
    exact .of_pow (π.toMonoidHom.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨toCl _ _ g ^ n, by
      simpa [π] using congrArg (Cl.map le_rfl (show (T ∪ w.prime K) \ w.prime K ⊆ T from fun _ h => h.1.resolve_right h.2)) f⟩)) n0.ne')
  have a' : Fin0 T fr ψ c := ⟨⟨fun v hv g hg => (eq g (by simp [Z.unrOut_toCl v hv g hg])).trans (h.unr v hv g hg), a.pro⟩, a.fin, a.sen⟩
  have s := fun x y => hm_scaleRoots (f := (ev T W ψ).toRingHom) (x := x) (y := y) mν (lower K.toSubgroup W le).toRingHom 1
  simp only [Polynomial.scaleRoots_one, map_one, one_mul, eν, hm_scaleRoots m, RingHom.comp_id] at s
  rw [← show (ev T W ψ).toRingHom.comp (lower K.toSubgroup W le).toRingHom = _ from congrArg AlgHom.toRingHom (ev_comp a'.toIsPt hT hU le), ← s, e1 ψ c a']
  refine .trans (congrArg _ ?_) (homogenization_mul_mul.trans (mul_eq_zero_of_right _ (root _ ψ c ⟨a'.toIsPt, eq⟩ (G.bk a).toBK)))
  rw [Wt0.val_smul, Wt0.val_smul, e2 ψ c a', ← Wt0.ev_lower a'.toIsPt hT hU le, hF.low]
  simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring

theorem hasEq (I : Imports W fr z u T₀) (I' : Imports W fr' z u' T₀') (wide : Wide t K T₀) (hΔ : AllXi Δ) (hF : IsZ T₀ (algebraMap ℂ_[p] _ (u 0)) F d)
    (hT : IsLevel K T) (k : T₀ ⊆ T) (h : IsPt T χ) (fin : IsOfFinOrder χ) : HasEq True χ (F T) (d T • Δ T) := by
  let J := {w | w ∉ T₀ ∧ ¬ w.IsDeep K ∧ TrivOn (up χ) w.I}
  have st : IsStable K J := fun g hg w ⟨a, b, c⟩ => ⟨fun e => a (by simpa using wide.level.stable _ (inv_mem hg) _ e),
    fun e => b (by simpa using e.smul (inv_mem hg)), fun x hx => by simpa using c (⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩) (Place.mem_I_smul.1 hx)⟩
  have k0 : T₀ ⊆ T \ J := fun w h => ⟨k h, fun e => e.1 h⟩
  have hS : IsLevel K (T \ J) := ⟨hT.toIsPrimeSet.diff st, wide.level.pPlaces_subset.trans k0⟩
  have pt : IsPt (T \ J) χ := ⟨fun w hw g hg => by
    by_cases c : w ∈ J
    exacts [up_one.1 (congrArg Units.val (c.2.2 g hg)), h.unr w (fun e => hw ⟨e, c⟩) g hg], h.pro⟩
  have wS := wide_mono wide hS k0
  have E := I.setup wS k0
  obtain ⟨U, a, wU, dU, cr⟩ := E.H.cross W I.le hS
  obtain rfl := I.C8_4 I' wS k0 cr wU.level dU
  have := MixedFunctionalEquation.induct (fun U => T \ J ⊆ U ∧ HasEq True χ (F U) (d U • Δ U)) (Q := fun _ => True) hS.toIsPrimeSet (hT.toIsPrimeSet.diff hS.stable)
    (fun w _ => exists_seq K w) ⟨le_rfl, E.C9_3 hΔ cr wU.level dU (hF.mono k0) pt fin fun w hw n e => hw.1.2 ⟨fun a => n (I.zeta.deep w ⟨a, hw.2⟩), n, e⟩⟩
    fun U v hU _ m n _ e => ⟨e.1.trans Set.subset_union_left, ascend E hΔ (hF.mono k0) ⟨hU, hS.pPlaces_subset.trans e.1⟩ e.1 (pt_mono pt e.1) fin n
      (fun a => m.2 ⟨m.1, fun b => b.2.1 a⟩) e.2⟩
  rw [Set.union_diff_cancel Set.diff_subset] at this
  exact this.2

end

end ArtinSoluble.C.Crit
