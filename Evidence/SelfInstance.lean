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
  ("char-cap", .reasoned),  -- au
  ("char-write-once", .mechanized),  -- av
  ("char-main", .mechanized),  -- aw
  ("char-noncrossing", .mechanized),  -- ax
  ("char-representation", .mechanized),  -- ay
  ("char-owners", .mechanized),  -- az
  ("char-uniqueness", .mechanized),  -- ba
  ("char-rank", .mechanized),  -- bb
  ("char-cube", .mechanized),  -- bc
  ("char-complete", .mechanized),  -- bd
  ("char-three", .reasoned),  -- be
  ("char-error", .reasoned),  -- bf
  ("asm-pullback", .mechanized),  -- bg
  ("asm-pullback-reading", .reasoned),  -- bh
  ("char-limits", .mechanized),  -- bi
  ("asm-priced", .reasoned),  -- bj
  ("char-prior", .vouched),  -- bk
  ("rep-engage", .mechanized),  -- bl
  ("rep-faces", .mechanized),  -- bm
  ("rep-rice", .vouched),  -- bn
  ("rep-eon", .vouched),  -- bo
  ("rep-repair", .mechanized),  -- bp
  ("rep-exit-rule", .reasoned),  -- bq
  ("rep-exits", .vouched),  -- br
  ("rep-representation", .mechanized),  -- bs
  ("rep-asymmetry", .mechanized),  -- bt
  ("rep-open", .mechanized),  -- bu
  ("instances-engage", .given),  -- bv
  ("inst-class-named", .anonymous),  -- bw
  ("inst-class-named", .mechanized),  -- bx
  ("inst-class", .given),  -- by
  ("inst-class", .mechanized),  -- bz
  ("inst-class", .anonymous),  -- ca
  ("inst-class", .anonymous),  -- cb
  ("inst-axes", .mechanized),  -- cc
  ("inst-constructed", .mechanized),  -- cd
  ("inst-bound", .reasoned),  -- ce
  ("inst-bound", .mechanized),  -- cf
  ("inst-bound", .anonymous),  -- cg
  ("inst-consistency", .anonymous),  -- ch
  ("inst-scale", .anonymous),  -- ci
  ("inst-currency", .reasoned),  -- cj
  ("inst-currency", .mechanized),  -- ck
  ("inst-currency", .anonymous),  -- cl
  ("inst-why-eusynoptic-proofs", .reasoned),  -- cm
  ("inst-ads-line", .anonymous),  -- cn
  ("inst-practical-natural", .anonymous),  -- co
  ("inst-identity", .mechanized),  -- cp
  ("inst-identity", .anonymous),  -- cq
  ("inst-identity-residue", .reasoned),  -- cr
  ("inst-identity-joint", .mechanized),  -- cs
  ("inst-surety", .mechanized),  -- ct
  ("inst-ceiling-nesting", .mechanized),  -- cu
  ("inst-ceiling-objective", .reasoned),  -- cv
  ("self-instance-guard", .given),  -- cw
  ("self-instance-classify", .reasoned),  -- cx
  ("self-instance-basis", .mechanized),  -- cy
  ("self-instance-classify", .reasoned),  -- cz
  ("related-work-engage", .given),  -- da
  ("rw-question-not-posed", .anonymous),  -- db
  ("rw-by-coordinate", .anonymous),  -- dc
  ("rw-concession", .anonymous),  -- dd
  ("rw-concession", .reasoned),  -- de
  ("rw-trust-literatures", .anonymous),  -- df
  ("rw-near-compositions", .anonymous),  -- dg
  ("rw-near-compositions", .mechanized),  -- dh
  ("rw-lifting", .anonymous),  -- di
  ("rw-lifting", .mechanized),  -- dj
  ("field-engage", .given),  -- dk
  ("field-table", .anonymous),  -- dl
  ("field-nix", .anonymous),  -- dm
  ("field-nix", .reasoned),  -- dn
  ("field-table", .anonymous),  -- do
  ("field-table", .reasoned),  -- dp
  ("scope-guard", .mechanized),  -- dq
  ("scope-guard", .reasoned),  -- dr
  ("scope-guard", .anonymous),  -- ds
  ("scope-engage", .given),  -- dt
  ("scope-guard", .anonymous),  -- du
  ("scope-guard", .reasoned),  -- dv
  ("scope-guard", .reasoned),  -- dw
  ("scope-guard", .given),  -- dx
  ("scope-one-message", .anonymous),  -- dy
  ("scope-no-prover", .reasoned),  -- dz
  ("scope-polynomial-stratum", .reasoned),  -- ea
  ("scope-polynomial-stratum", .mechanized),  -- eb
  ("scope-binding", .mechanized),  -- ec
  ("scope-representation-reading", .mechanized),  -- ed
  ("scope-classifies-nothing", .anonymous),  -- ee
  ("scope-commitment-source", .reasoned),  -- ef
  ("scope-commitment-source", .mechanized),  -- eg
  ("scope-commitment-source", .reasoned),  -- eh
  ("scope-commitment-source", .anonymous),  -- ei
  ("scope-one-vouch", .mechanized),  -- ej
  ("scope-out", .given),  -- ek
  ("future-work-engage", .given),  -- el
  ("fw-tree-records", .reasoned),  -- em
  ("fw-tree-records", .given),  -- en
  ("fw-crypto", .mechanized),  -- eo
  ("fw-crypto", .given),  -- ep
  ("fw-crypto", .anonymous),  -- eq
  ("fw-distsys", .reasoned),  -- er
  ("fw-distsys", .given),  -- es
  ("fw-distsys", .anonymous),  -- et
  ("fw-db-kr", .anonymous),  -- eu
  ("fw-epistemic", .anonymous),  -- ev
  ("fw-lifting", .mechanized),  -- ew
  ("fw-lifting", .given),  -- ex
  ("fw-growth-model", .anonymous),  -- ey
  ("fw-security", .given),  -- ez
  ("fw-engine", .anonymous),  -- fa
  ("fw-law", .anonymous),  -- fb
  ("fw-companions", .given),  -- fc
  ("conclusion-engage", .mechanized),  -- fd
  ("conclusion-engage", .given),  -- fe
  ("concl-the-line-closed", .given),  -- ff
  ("ack-write", .given),  -- fg
  ("ack-write", .anonymous)  -- fh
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
