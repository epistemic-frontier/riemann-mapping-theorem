$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Mathbox for the Riemann mapping project
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Standalone extension by the Epistemic Frontier project.
  This section is outside the upstream set.mm distribution.
  See the repository for proof provenance and replay instructions.
$)

${
  rmanb.a $e |- ( ph -> A e. CC ) $.
  rmanb.r $e |- ( ph -> R e. RR+ ) $.
  $( Complex balls of positive real radius are open. $)
  rmanbop $p |- ( ph -> ( A ( ball ` ( abs o. - ) ) R ) e. ( TopOpen ` CCfld )
    ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cA cc wcel cR cxr wcel cA cR cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv wcel cabs cmin ccom cc cxmet cfv
      wcel wph cnxmet a1i rmanb.a wph cR rmanb.r rpxrd cabs cmin ccom cA cR
      ccnfld ctopn cfv cc ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopn
      blopn syl3anc $.
  $( A complex ball is a subset of the plane. $)
  rmanbss $p |- ( ph -> ( A ( ball ` ( abs o. - ) ) R ) C_ CC ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cA cc wcel cR cxr wcel cA cR cabs
      cmin ccom cbl cfv co cc wss cabs cmin ccom cc cxmet cfv wcel wph cnxmet
      a1i rmanb.a wph cR rmanb.r rpxrd cabs cmin ccom cA cR cc blssm syl3anc
      $.
  $( A ball of positive real radius contains its center. $)
  rmanbctr $p |- ( ph -> A e. ( A ( ball ` ( abs o. - ) ) R ) ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cA cc wcel cR crp wcel cA cA cR cabs
      cmin ccom cbl cfv co wcel cabs cmin ccom cc cxmet cfv wcel wph cnxmet
      a1i rmanb.a rmanb.r cabs cmin ccom cA cR cc blcntr syl3anc $.
  $( Such a ball is simply connected. $)
  rmanbsconn $p |- ( ph -> ( ( TopOpen ` CCfld ) |`t ( A ( ball ` ( abs o. - )
    ) R ) ) e. SConn ) $=
    wph cA cc wcel cR cxr wcel ccnfld ctopn cfv cA cR cabs cmin ccom cbl cfv
      co crest co csconn wcel rmanb.a wph cR rmanb.r rpxrd cA cR cA cR cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv ccnfld ctopn cfv cA cR cabs cmin
      ccom cbl cfv co crest co ccnfld ctopn cfv eqid cA cR cabs cmin ccom cbl
      cfv co eqid ccnfld ctopn cfv cA cR cabs cmin ccom cbl cfv co crest co
      eqid blsconn syl2anc $.
  rmanb.x $e |- ( ph -> X e. CC ) $.
  $( Membership in a complex ball written in terms of the modulus. $)
  rmanbel $p |- ( ph -> ( X e. ( A ( ball ` ( abs o. - ) ) R ) <-> ( abs ` ( X
    - A ) ) < R ) ) $=
    wph cX cA cR cabs cmin ccom cbl cfv co wcel cX cA cabs cmin ccom co cR clt
      wbr cX cA cmin co cabs cfv cR clt wbr wph cabs cmin ccom cc cxmet cfv
      wcel cR cxr wcel wa cA cc wcel cX cc wcel wa cX cA cR cabs cmin ccom cbl
      cfv co wcel cX cA cabs cmin ccom co cR clt wbr wb wph cabs cmin ccom cc
      cxmet cfv wcel cR cxr wcel cabs cmin ccom cc cxmet cfv wcel wph cnxmet
      a1i wph cR rmanb.r rpxrd jca wph cA cc wcel cX cc wcel rmanb.a rmanb.x
      jca cX cabs cmin ccom cA cR cc elbl3 syl2anc wph cX cA cabs cmin ccom co
      cX cA cmin co cabs cfv cR clt wph cX cc wcel cA cc wcel cX cA cabs cmin
      ccom co cX cA cmin co cabs cfv wceq rmanb.x rmanb.a cX cA cabs cmin ccom
      cabs cmin ccom eqid cnmetdval syl2anc breq1d bitrd $.
  $( Translation and rescaling turn the radius condition into a unit modulus
    bound. $)
  rmanbnorm $p |- ( ph -> ( X e. ( A ( ball ` ( abs o. - ) ) R ) <-> ( abs ` (
    ( X - A ) / R ) ) < 1 ) ) $=
    wph cX cA cR cabs cmin ccom cbl cfv co wcel cX cA cmin co cabs cfv cR clt
      wbr cX cA cmin co cR cdiv co cabs cfv c1 clt wbr wph cA cR cX rmanb.a
      rmanb.r rmanb.x rmanbel wph cX cA cmin co cR cdiv co cabs cfv c1 clt wbr
      cX cA cmin co cabs cfv cR cdiv co c1 clt wbr cX cA cmin co cabs cfv cR
      clt wbr wph cX cA cmin co cR cdiv co cabs cfv cX cA cmin co cabs cfv cR
      cdiv co c1 clt wph cX cA cmin co cR cdiv co cabs cfv cX cA cmin co cabs
      cfv cR cabs cfv cdiv co cX cA cmin co cabs cfv cR cdiv co wph cX cA cmin
      co cR wph cX cA rmanb.x rmanb.a subcld wph cR rmanb.r rpcnd wph cR
      rmanb.r rpne0d absdivd wph cR cabs cfv cR cX cA cmin co cabs cfv cdiv
      wph cR wph cR rmanb.r rpred wph cR rmanb.r rpge0d absidd oveq2d eqtrd
      breq1d wph cX cA cmin co cabs cfv cr wcel cR crp wcel cX cA cmin co cabs
      cfv cR cdiv co c1 clt wbr cX cA cmin co cabs cfv cR clt wbr wb wph cX cA
      cmin co wph cX cA rmanb.x rmanb.a subcld abscld rmanb.r cX cA cmin co
      cabs cfv cR divlt1lt syl2anc bitrd bitr4d $.
$}
