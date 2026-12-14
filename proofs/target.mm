  rmdkss $p |- { z e. CC | ( abs ` z ) < 1 } C_ CC $=
    vz cv cabs cfv c1 clt wbr vz cc crab cc wss cc0 c1 cabs cmin ccom cbl cfv
      co cc wss rmdkbss vz cv cabs cfv c1 clt wbr vz cc crab cc0 c1 cabs cmin
      ccom cbl cfv co cc vz rmdkeq sseq1i mpbir $.
  $( The boundary point 1 is outside the open disk. $)
  rmdk1 $p |- -. 1 e. { z e. CC | ( abs ` z ) < 1 } $=
    c1 vz cv cabs cfv c1 clt wbr vz cc crab wcel c1 c1 clt wbr c1 1re ltnri c1
      vz cv cabs cfv c1 clt wbr vz cc crab wcel c1 cabs cfv c1 clt wbr c1 c1
      clt wbr c1 vz cv cabs cfv c1 clt wbr vz cc crab wcel c1 cc wcel c1 cabs
      cfv c1 clt wbr vz c1 rmdkel simprbi c1 cabs cfv c1 c1 clt abs1 breq1i
      sylib mto $.
  rmdkps $p |- { z e. CC | ( abs ` z ) < 1 } C. CC $=
    c1 cc wcel c1 vz cv cabs cfv c1 clt wbr vz cc crab wcel wn vz cv cabs cfv
      c1 clt wbr vz cc crab cc wpss ax-1cn vz rmdk1 vz cv cabs cfv c1 clt wbr
      vz cc crab cc wss c1 cc wcel c1 vz cv cabs cfv c1 clt wbr vz cc crab
      wcel wn wa vz cv cabs cfv c1 clt wbr vz cc crab cc wpss wi vz rmdkss vz
      cv cabs cfv c1 clt wbr vz cc crab cc c1 ssnelpss ax-mp mp2an $.
  rmdkne $p |- { z e. CC | ( abs ` z ) < 1 } =/= (/) $=
    cc0 vz cv cabs cfv c1 clt wbr vz cc crab wcel vz cv cabs cfv c1 clt wbr vz
      cc crab c0 wne vz rmdk0 vz cv cabs cfv c1 clt wbr vz cc crab cc0 ne0i
      ax-mp $.
  $( The open disk with its complex subspace topology is simply connected. $)
  rmdksc $p |- ( ( TopOpen ` CCfld ) |`t { z e. CC | ( abs ` z ) < 1 } ) e.
    SConn $=
    cc0 cc wcel c1 cxr wcel ccnfld ctopn cfv vz cv cabs cfv c1 clt wbr vz cc
      crab crest co csconn wcel 0cn 1xr cc0 c1 vz cv cabs cfv c1 clt wbr vz cc
      crab ccnfld ctopn cfv ccnfld ctopn cfv vz cv cabs cfv c1 clt wbr vz cc
      crab crest co ccnfld ctopn cfv eqid vz rmdkeq ccnfld ctopn cfv vz cv
      cabs cfv c1 clt wbr vz cc crab crest co eqid blsconn mp2an $.
  $( All four source conditions of the Riemann mapping problem hold for the
    unit disk. $)
  rmdkdomain $p |- ( ( { z e. CC | ( abs ` z ) < 1 } e. ( TopOpen ` CCfld ) /\
    { z e. CC | ( abs ` z ) < 1 } C. CC ) /\ ( { z e. CC | ( abs ` z ) < 1 }
    =/= (/) /\ ( ( TopOpen ` CCfld ) |`t { z e. CC | ( abs ` z ) < 1 } ) e.
    SConn ) ) $=
    vz cv cabs cfv c1 clt wbr vz cc crab ccnfld ctopn cfv wcel vz cv cabs cfv
      c1 clt wbr vz cc crab cc wpss wa vz cv cabs cfv c1 clt wbr vz cc crab c0
      wne ccnfld ctopn cfv vz cv cabs cfv c1 clt wbr vz cc crab crest co
      csconn wcel wa vz cv cabs cfv c1 clt wbr vz cc crab ccnfld ctopn cfv
      wcel vz cv cabs cfv c1 clt wbr vz cc crab cc wpss vz rmdkop vz rmdkps
      pm3.2i vz cv cabs cfv c1 clt wbr vz cc crab c0 wne ccnfld ctopn cfv vz
      cv cabs cfv c1 clt wbr vz cc crab crest co csconn wcel vz rmdkne vz
      rmdksc pm3.2i pm3.2i $.
${
  $d f F $.
  $d f A $.
  $d f B $.
  $( Substitution for a map in the full biholomorphism predicate. $)
  rmbheq $p |- ( f = F -> ( ( f : A -1-1-onto-> B /\ A C_ dom ( CC _D f ) /\ B
    C_ dom ( CC _D `' f ) ) <-> ( F : A -1-1-onto-> B /\ A C_ dom ( CC _D F )
    /\ B C_ dom ( CC _D `' F ) ) ) ) $=
    vf cv cF wceq cA cB vf cv wf1o cA cB cF wf1o cA cc vf cv cdv co cdm wss cA
      cc cF cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss cB cc cF ccnv cdv
      co cdm wss cA cB vf cv cF f1oeq1 vf cv cF wceq cc vf cv cdv co cdm cc cF
      cdv co cdm cA vf cv cF wceq cc vf cv cdv co cc cF cdv co vf cv cF wceq
      vf cv cF cc cdv vf cv cF wceq id oveq2d dmeqd sseq2d vf cv cF wceq cc vf
      cv ccnv cdv co cdm cc cF ccnv cdv co cdm cB vf cv cF wceq cc vf cv ccnv
      cdv co cc cF ccnv cdv co vf cv cF wceq vf cv ccnv cF ccnv cc cdv vf cv
      cF cnveq oveq2d dmeqd sseq2d 3anbi123d $.
$}

${
  $d f F $.
  $d f A $.
  $d f B $.
  rmbhex.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmbhex.2 $e |- ( ph -> ( F : A -1-1-onto-> B /\ A C_ dom ( CC _D F ) /\ B C_
    dom ( CC _D `' F ) ) ) $.
  $( A concrete biholomorphism on an open source supplies an existential
    witness. $)
  rmbhex $p |- ( ph -> E. f ( f : A -1-1-onto-> B /\ A C_ dom ( CC _D f ) /\ B
    C_ dom ( CC _D `' f ) ) ) $=
    wph cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co
      cdm wss w3a cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss w3a vf cvv cF wph cA cB ccnfld ctopn cfv cF wph cA cB cF wf1o cA
      cB cF wf wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss w3a cA cB cF wf1o rmbhex.2 cA cB cF wf1o cA cc cF cdv co cdm wss
      cB cc cF ccnv cdv co cdm wss simp1 syl cA cB cF f1of syl rmbhex.1 fexd
      rmbhex.2 cA cB vf cF rmbheq spcedv $.
$}

  $( The restricted identity and its inverse are complex differentiable on the
    whole open set. $)
  rmbhid $p |- ( A e. ( TopOpen ` CCfld ) -> ( ( _I |` A ) : A -1-1-onto-> A
    /\ A C_ dom ( CC _D ( _I |` A ) ) /\ A C_ dom ( CC _D `' ( _I |` A ) ) ) )
    $=
    cA ccnfld ctopn cfv wcel cA cA cid cA cres wf1o cA cc cid cA cres cdv co
      cdm wss cA cc cid cA cres ccnv cdv co cdm wss cA cA cid cA cres wf1o cA
      ccnfld ctopn cfv wcel cA f1oi a1i cA rmhol cA ccnfld ctopn cfv wcel cA
      cc cid cA cres cdv co cdm wss cA cc cid cA cres ccnv cdv co cdm wss cA
      rmhol cc cid cA cres ccnv cdv co cdm cc cid cA cres cdv co cdm cA cc cid
      cA cres ccnv cdv co cc cid cA cres cdv co cid cA cres ccnv cid cA cres
      cc cdv cA cnvresid oveq2i dmeqi sseq2i sylibr 3jca $.
${
  $d f A $.
  rmbhidex $p |- ( A e. ( TopOpen ` CCfld ) -> E. f ( f : A -1-1-onto-> A /\ A
    C_ dom ( CC _D f ) /\ A C_ dom ( CC _D `' f ) ) ) $=
    cA ccnfld ctopn cfv wcel cA cA vf cid cA cres cA ccnfld ctopn cfv wcel id
      cA rmbhid rmbhex $.
$}

${
  $d z f $.
  $( The Riemann mapping conclusion with the open unit disk as source. $)
  rmdiskcase $p |- E. f ( f : { z e. CC | ( abs ` z ) < 1 } -1-1-onto-> { z e.
    CC | ( abs ` z ) < 1 } /\ { z e. CC | ( abs ` z ) < 1 } C_ dom ( CC _D f )
    /\ { z e. CC | ( abs ` z ) < 1 } C_ dom ( CC _D `' f ) ) $=
    vz cv cabs cfv c1 clt wbr vz cc crab ccnfld ctopn cfv wcel vz cv cabs cfv
      c1 clt wbr vz cc crab vz cv cabs cfv c1 clt wbr vz cc crab vf cv wf1o vz
      cv cabs cfv c1 clt wbr vz cc crab cc vf cv cdv co cdm wss vz cv cabs cfv
      c1 clt wbr vz cc crab cc vf cv ccnv cdv co cdm wss w3a vf wex vz rmdkop
      vz cv cabs cfv c1 clt wbr vz cc crab vf rmbhidex ax-mp $.
  $( A nonvacuous instance. Both the source conditions and the existential
    conclusion are proved. $)
  rmdiskfull $p |- ( ( ( { z e. CC | ( abs ` z ) < 1 } e. ( TopOpen ` CCfld )
    /\ { z e. CC | ( abs ` z ) < 1 } C. CC ) /\ ( { z e. CC | ( abs ` z ) < 1
    } =/= (/) /\ ( ( TopOpen ` CCfld ) |`t { z e. CC | ( abs ` z ) < 1 } ) e.
    SConn ) ) /\ E. f ( f : { z e. CC | ( abs ` z ) < 1 } -1-1-onto-> { z e.
    CC | ( abs ` z ) < 1 } /\ { z e. CC | ( abs ` z ) < 1 } C_ dom ( CC _D f )
    /\ { z e. CC | ( abs ` z ) < 1 } C_ dom ( CC _D `' f ) ) ) $=
    vz cv cabs cfv c1 clt wbr vz cc crab ccnfld ctopn cfv wcel vz cv cabs cfv
      c1 clt wbr vz cc crab cc wpss wa vz cv cabs cfv c1 clt wbr vz cc crab c0
      wne ccnfld ctopn cfv vz cv cabs cfv c1 clt wbr vz cc crab crest co
      csconn wcel wa wa vz cv cabs cfv c1 clt wbr vz cc crab vz cv cabs cfv c1
      clt wbr vz cc crab vf cv wf1o vz cv cabs cfv c1 clt wbr vz cc crab cc vf
      cv cdv co cdm wss vz cv cabs cfv c1 clt wbr vz cc crab cc vf cv ccnv cdv
      co cdm wss w3a vf wex vz rmdkdomain vz vf rmdiskcase pm3.2i $.
$}

${
  $d A f $.
  $d B f $.
  $d ph f $.
  rmfrommax.1 $e |- ( ph -> E. f e. C ( f : A -1-1-onto-> B /\ 0 < ( M ` f ) )
    ) $.
  rmfrommax.2 $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> A C_ dom ( CC
    _D f ) ) $.
  rmfrommax.3 $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> ran f C_ dom (
    CC _D `' f ) ) $.
  $( For positive candidates, the inverse need only be holomorphic on the
    actual image. Surjectivity then supplies the target domain. $)
  rmfrommax $p |- ( ph -> E. f ( f : A -1-1-onto-> B /\ A C_ dom ( CC _D f )
    /\ B C_ dom ( CC _D `' f ) ) ) $=
    wph cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr wa vf cC wrex cA cB vf cv
      wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss w3a vf
      wex rmfrommax.1 wph cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr wa cA cB
      vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss
      w3a vf wex vf cC wph vf nfv cA cB vf cv wf1o cA cc vf cv cdv co cdm wss
      cB cc vf cv ccnv cdv co cdm wss w3a vf nfe1 wph vf cv cC wcel cA cB vf
      cv wf1o cc0 vf cv cM cfv clt wbr wa cA cB vf cv wf1o cA cc vf cv cdv co
      cdm wss cB cc vf cv ccnv cdv co cdm wss w3a vf wex wi wph vf cv cC wcel
      wa cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr wa cA cB vf cv wf1o cA cc
      vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss w3a vf wex wph vf
      cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr wa wa cA cB vf
      cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss w3a
      cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm
      wss w3a vf wex wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv
      clt wbr wa wa cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv
      ccnv cdv co cdm wss wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM
      cfv clt wbr simprl wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM
      cfv clt wbr wa wa wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa cA cc
      vf cv cdv co cdm wss wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM
      cfv clt wbr wa wa wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wph vf
      cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr wa simpl wph vf
      cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr simprr jca
      rmfrommax.2 syl wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv
      clt wbr wa wa vf cv crn cc vf cv ccnv cdv co cdm wss cB cc vf cv ccnv
      cdv co cdm wss wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv
      clt wbr wa wa wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa vf cv crn
      cc vf cv ccnv cdv co cdm wss wph vf cv cC wcel wa cA cB vf cv wf1o cc0
      vf cv cM cfv clt wbr wa wa wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr
      wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr wa simpl
      wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr simprr
      jca rmfrommax.3 syl wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM
      cfv clt wbr wa wa vf cv crn cB cc vf cv ccnv cdv co cdm wph vf cv cC
      wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv clt wbr wa wa cA cB vf cv wfo
      vf cv crn cB wceq wph vf cv cC wcel wa cA cB vf cv wf1o cc0 vf cv cM cfv
      clt wbr wa wa cA cB vf cv wf1o cA cB vf cv wfo wph vf cv cC wcel wa cA
      cB vf cv wf1o cc0 vf cv cM cfv clt wbr simprl cA cB vf cv f1ofo syl cA
      cB vf cv forn syl sseq1d mpbid 3jca cA cB vf cv wf1o cA cc vf cv cdv co
      cdm wss cB cc vf cv ccnv cdv co cdm wss w3a vf 19.8a syl ex ex rexlimd
      mpd $.
$}
