-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

Generated from the paper's claim markers: one entry per claim of the
reviewer's guide, in its order, with the claim's obligation id and
grade. The two theorems check by kernel evaluation that every claim's
grade is `Evidence.classify`'s verdict on it, under the
instantiation of `Evidence.Grades`: once admitting only the build as
corroborator, once admitting the reader's re-run of an argument too.
-/

namespace Evidence.SelfInstance

open Evidence.Grades

/-- The paper's claims in the guide's order: obligation id and grade. -/
def claims : List (String × Grade) := [
  ("abstract-engage", .given),  -- a
  ("abs-line", .anonymous),  -- b
  ("abs-grants", .given),  -- c
  ("abs-jointly-necessary", .mechanized),  -- d
  ("abs-arity", .reasoned),  -- e
  ("abs-grammar", .anonymous),  -- f
  ("gram-composition", .mechanized),  -- g
  ("gram-interval", .mechanized),  -- h
  ("gram-two-calculi", .mechanized),  -- i
  ("abs-demonstration", .mechanized),  -- j
  ("abs-liveness-retro", .anonymous),  -- k
  ("abs-break", .mechanized),  -- l
  ("abs-axioms", .mechanized),  -- m
  ("abs-guard", .given),  -- n
  ("intro-engage", .given),  -- o
  ("intro-setting", .given),  -- p
  ("intro-grants", .given),  -- q
  ("intro-thesis", .mechanized),  -- r
  ("intro-axes", .given),  -- s
  ("intro-provenance-frame", .given),  -- t
  ("intro-cells", .mechanized),  -- u
  ("intro-purpose", .given),  -- v
  ("intro-theorem-named", .mechanized),  -- w
  ("intro-instances-named", .mechanized),  -- x
  ("intro-the-line", .anonymous),  -- y
  ("intro-industry", .anonymous),  -- z
  ("intro-discipline-stated", .given),  -- aa
  ("intro-lifting", .anonymous),  -- ab
  ("intro-contributions", .anonymous),  -- ac
  ("intro-lifting", .mechanized),  -- ad
  ("intro-engine-status", .anonymous),  -- ae
  ("intro-contributions", .anonymous),  -- af
  ("intro-contributions", .anonymous),  -- ag
  ("asm-grants", .given),  -- ah
  ("asm-grant-one", .mechanized),  -- ai
  ("asm-deployed", .vouched),  -- aj
  ("asm-grant-two", .reasoned),  -- ak
  ("asm-count", .mechanized),  -- al
  ("asm-adversary", .given),  -- am
  ("asm-bounds", .given),  -- an
  ("model-engage", .given),  -- ao
  ("model-thread", .mechanized),  -- ap
  ("model-forced", .mechanized),  -- aq
  ("model-free", .reasoned),  -- ar
  ("char-engage", .given),  -- as
  ("char-legs", .mechanized),  -- at
  ("char-cap", .mechanized),  -- au
  ("char-write-once", .mechanized),  -- av
  ("char-main", .mechanized),  -- aw
  ("asm-pullback", .mechanized),  -- ax
  ("asm-pullback-reading", .reasoned),  -- ay
  ("char-limits", .mechanized),  -- az
  ("asm-priced", .reasoned),  -- ba
  ("char-noncrossing", .mechanized),  -- bb
  ("char-representation", .mechanized),  -- bc
  ("char-owners", .mechanized),  -- bd
  ("char-uniqueness", .mechanized),  -- be
  ("char-rank", .mechanized),  -- bf
  ("char-cube", .mechanized),  -- bg
  ("char-complete", .mechanized),  -- bh
  ("char-three", .reasoned),  -- bi
  ("char-error", .reasoned),  -- bj
  ("char-prior", .vouched),  -- bk
  ("rep-engage", .given),  -- bl
  ("rep-faces", .mechanized),  -- bm
  ("rep-eon", .vouched),  -- bn
  ("rep-repair", .mechanized),  -- bo
  ("rep-asymmetry", .mechanized),  -- bp
  ("rep-open", .mechanized),  -- bq
  ("instances-engage", .given),  -- br
  ("inst-class-named", .anonymous),  -- bs
  ("inst-class-named", .mechanized),  -- bt
  ("inst-class", .given),  -- bu
  ("inst-class", .mechanized),  -- bv
  ("inst-class", .anonymous),  -- bw
  ("inst-class", .anonymous),  -- bx
  ("inst-axes", .mechanized),  -- by
  ("inst-constructed", .mechanized),  -- bz
  ("inst-bound", .reasoned),  -- ca
  ("inst-bound", .mechanized),  -- cb
  ("inst-bound", .anonymous),  -- cc
  ("inst-consistency", .anonymous),  -- cd
  ("inst-scale", .anonymous),  -- ce
  ("inst-currency", .reasoned),  -- cf
  ("inst-currency", .mechanized),  -- cg
  ("inst-currency", .anonymous),  -- ch
  ("inst-why-eusynoptic-proofs", .reasoned),  -- ci
  ("inst-ads-line", .anonymous),  -- cj
  ("inst-practical-natural", .anonymous),  -- ck
  ("inst-identity", .mechanized),  -- cl
  ("inst-identity", .anonymous),  -- cm
  ("inst-identity-residue", .reasoned),  -- cn
  ("inst-identity-joint", .mechanized),  -- co
  ("inst-surety", .mechanized),  -- cp
  ("inst-ceiling-nesting", .mechanized),  -- cq
  ("inst-ceiling-objective", .reasoned),  -- cr
  ("self-instance-guard", .given),  -- cs
  ("self-instance-classify", .reasoned),  -- ct
  ("self-instance-basis", .mechanized),  -- cu
  ("self-instance-classify", .reasoned),  -- cv
  ("related-work-engage", .given),  -- cw
  ("rw-question-not-posed", .anonymous),  -- cx
  ("rw-by-coordinate", .anonymous),  -- cy
  ("rw-concession", .anonymous),  -- cz
  ("rw-concession", .reasoned),  -- da
  ("rw-trust-literatures", .anonymous),  -- db
  ("rw-near-compositions", .anonymous),  -- dc
  ("rw-near-compositions", .mechanized),  -- dd
  ("rw-lifting", .anonymous),  -- de
  ("rw-lifting", .mechanized),  -- df
  ("field-engage", .given),  -- dg
  ("field-table", .anonymous),  -- dh
  ("field-nix", .anonymous),  -- di
  ("field-nix", .reasoned),  -- dj
  ("field-table", .anonymous),  -- dk
  ("field-table", .reasoned),  -- dl
  ("scope-guard", .mechanized),  -- dm
  ("scope-guard", .reasoned),  -- dn
  ("scope-guard", .anonymous),  -- do
  ("scope-engage", .given),  -- dp
  ("scope-guard", .anonymous),  -- dq
  ("scope-guard", .reasoned),  -- dr
  ("scope-guard", .reasoned),  -- ds
  ("scope-guard", .given),  -- dt
  ("scope-one-message", .anonymous),  -- du
  ("scope-no-prover", .reasoned),  -- dv
  ("scope-polynomial-stratum", .reasoned),  -- dw
  ("scope-polynomial-stratum", .mechanized),  -- dx
  ("scope-binding", .mechanized),  -- dy
  ("scope-representation-reading", .mechanized),  -- dz
  ("scope-classifies-nothing", .anonymous),  -- ea
  ("scope-commitment-source", .reasoned),  -- eb
  ("scope-commitment-source", .mechanized),  -- ec
  ("scope-commitment-source", .reasoned),  -- ed
  ("scope-commitment-source", .anonymous),  -- ee
  ("scope-one-vouch", .mechanized),  -- ef
  ("scope-out", .given),  -- eg
  ("future-work-engage", .given),  -- eh
  ("fw-tree-records", .reasoned),  -- ei
  ("fw-tree-records", .given),  -- ej
  ("fw-crypto", .mechanized),  -- ek
  ("fw-crypto", .given),  -- el
  ("fw-crypto", .anonymous),  -- em
  ("fw-distsys", .reasoned),  -- en
  ("fw-distsys", .given),  -- eo
  ("fw-distsys", .anonymous),  -- ep
  ("fw-db-kr", .anonymous),  -- eq
  ("fw-epistemic", .anonymous),  -- er
  ("fw-lifting", .mechanized),  -- es
  ("fw-lifting", .given),  -- et
  ("fw-growth-model", .anonymous),  -- eu
  ("fw-security", .given),  -- ev
  ("fw-engine", .anonymous),  -- ew
  ("fw-law", .anonymous),  -- ex
  ("fw-companions", .given),  -- ey
  ("conclusion-engage", .mechanized),  -- ez
  ("conclusion-engage", .given),  -- fa
  ("concl-the-line-closed", .given),  -- fb
  ("ack-write", .given),  -- fc
  ("ack-write", .anonymous)  -- fd
]

/-- **The grades are the classifier's verdicts, admitting only the
    build.** Given claims are given, anonymous ones
    unestablished, vouched and reasoned ones vouched, mechanized ones
    closed. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the classifier's verdicts, admitting the reader's
    re-run.** As `grades_machineOnly`, except that reasoned claims
    are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

end Evidence.SelfInstance
