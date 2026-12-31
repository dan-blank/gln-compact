import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic

namespace ArtinAllFields.AppS.Points
open ArtinSoluble Matrix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Z : Set (Place p)} {σ : Type} {v : σ → Place p}
  {w : Place p} {τ φ : K.toSubgroup} {A κ ι : Type} [CommRing A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι]
  {ρ : MatRep K.toSubgroup ι κ} {h y : K.toSubgroup → ι → κ}

omit [Fact p.Prime] in
theorem isReps_add (hS : IsStable K S) (hv : IsReps K S v) (hw : w ∉ S) :
    IsReps K (S ∪ w.prime K) fun i : Option σ => i.elim w v where
  mem | none => .inr (Place.mem_prime_self _ _) | some i => .inl (hv.mem i)
  surj z := by
    rintro (a | a)
    · obtain ⟨i, a⟩ := hv.surj z a
      exact ⟨some i, a⟩
    · exact ⟨none, a⟩
  inj
    | none, none, _, _, _ => rfl
    | none, some j, g, hg, (e : g • w = v j) => (hw ((hS.smul_mem_iff hg).1 (e ▸ hv.mem j))).elim
    | some i, none, g, hg, (e : g • v i = w) => (hw (e ▸ hS g hg _ (hv.mem i))).elim
    | some i, some j, g, hg, e => congrArg some (hv.inj i j g hg e)

variable [CA.IsCNL A]

theorem lower (hρ : ρ.IsRep A S) (hw : w ∉ S) (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hh : h ∈ ρ.cocycles A (S ∪ w.prime K))
    (h0 : h τ = 0) : h ∈ ρ.cocycles A S :=
  Lines.lower hh (fun g hg x => by rw [MatRep.lin_apply, hρ.unr g hg, one_mulVec])
    fun _ a b => ⟨_, hq, hw, a.resolve_left b, by simpa only [Lines.inK_coe] using h0⟩

end ArtinAllFields.AppS.Points
