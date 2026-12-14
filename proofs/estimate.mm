${
  $d x A $.
  $d x B $.
  $d x C $.
  $d x D $.
  $d x F $.
  $d y A $.
  $d y B $.
  $d y C $.
  $d y D $.
  $d y F $.
  $d z A $.
  $d z B $.
  $d z C $.
  $d z D $.
  $d z F $.
  $d u A $.
  $d u B $.
  $d u C $.
  $d u D $.
  $d u F $.
  $d v A $.
  $d v B $.
  $d v C $.
  $d v D $.
  $d v F $.
  $d t A $.
  $d t B $.
  $d t C $.
  $d t D $.
  $d t F $.
  $d r A $.
  $d r B $.
  $d r C $.
  $d r D $.
  $d r F $.
  $d w A $.
  $d w B $.
  $d w C $.
  $d w D $.
  $d w F $.
  $d x y z u v t r w $.
  $d x ph $.
  rmestnum.a $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmestnum.0 $e |- ( ph -> 0 e. A ) $.
  rmestnum.b $e |- ( ph -> B C_ A ) $.
  rmestnum.d $e |- ( ph -> D C_ A ) $.
  rmestnum.c $e |- ( ph -> C e. RR+ ) $.
  rmestnum.n $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A
    ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmestnum.e $e |- ( ph -> A. t e. RR+ A. u e. { r e. ( ( 0 ( ball ` ( abs o.
    - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } A. v e. { r
    e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom
    ( CC _D r ) ) } ( A. y e. D ( abs ` ( ( u ` y ) - ( v ` y ) ) ) < t -> A.
    z e. B ( abs ` ( ( ( CC _D u ) ` z ) - ( ( CC _D v ) ` z ) ) ) < ( C x. t
    ) ) ) $.
  $( Set the comparison map to zero and the input tolerance to one. The
    estimate now bounds the derivative of every normalized disk map on the
    smaller compact set. $)
  rmestnum $p |- ( ph -> A. z e. B ( abs ` ( ( CC _D F ) ` z ) ) <_ C ) $=
    wph vx cv cc cF cdv co cfv cabs cfv cC cle wbr vx cB wral vz cv cc cF cdv
      co cfv cabs cfv cC cle wbr vz cB wral wph vx cv cc cF cdv co cfv cabs
      cfv cC cle wbr vx cB wph vx cv cB wcel wa vw cA cC cF vx cv vr wph cF
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wcel vx cv cB wcel rmestnum.n adantr wph
      cB cA vx cv rmestnum.b sselda wph cA ccnfld ctopn cfv wcel vx cv cB wcel
      rmestnum.a adantr wph cC crp wcel vx cv cB wcel rmestnum.c adantr wph vx
      cv cc cF cdv co cfv vx cv cc vw cA cc0 cmpt cdv co cfv cmin co cabs cfv
      cC c1 cmul co clt wbr vx cB wph vz cv cc cF cdv co cfv vz cv cc vw cA
      cc0 cmpt cdv co cfv cmin co cabs cfv cC c1 cmul co clt wbr vz cB wral vx
      cv cc cF cdv co cfv vx cv cc vw cA cc0 cmpt cdv co cfv cmin co cabs cfv
      cC c1 cmul co clt wbr vx cB wral wph vy cv cF cfv vy cv vw cA cc0 cmpt
      cfv cmin co cabs cfv c1 clt wbr vy cD wral vz cv cc cF cdv co cfv vz cv
      cc vw cA cc0 cmpt cdv co cfv cmin co cabs cfv cC c1 cmul co clt wbr vz
      cB wral wph vx cv cF cfv vx cv vw cA cc0 cmpt cfv cmin co cabs cfv c1
      clt wbr vx cD wral vy cv cF cfv vy cv vw cA cc0 cmpt cfv cmin co cabs
      cfv c1 clt wbr vy cD wral wph vx cv cF cfv vx cv vw cA cc0 cmpt cfv cmin
      co cabs cfv c1 clt wbr vx cD wph vx cv cD wcel wa vw cA cF vx cv vr wph
      cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co crab wcel vx cv cD wcel rmestnum.n
      adantr wph cD cA vx cv rmestnum.d sselda rmzerol ralrimiva vx cv cF cfv
      vx cv vw cA cc0 cmpt cfv cmin co cabs cfv c1 clt wbr vy cv cF cfv vy cv
      vw cA cc0 cmpt cfv cmin co cabs cfv c1 clt wbr vx vy cD vx cv vy cv wceq
      vx cv cF cfv vx cv vw cA cc0 cmpt cfv cmin co cabs cfv vy cv cF cfv vy
      cv vw cA cc0 cmpt cfv cmin co cabs cfv c1 clt vx cv vy cv wceq vx cv cF
      cfv vx cv vw cA cc0 cmpt cfv cmin co vy cv cF cfv vy cv vw cA cc0 cmpt
      cfv cmin co cabs vx cv vy cv wceq vx cv cF cfv vy cv cF cfv vx cv vw cA
      cc0 cmpt cfv vy cv vw cA cc0 cmpt cfv cmin vx cv vy cv cF fveq2 vx cv vy
      cv vw cA cc0 cmpt fveq2 oveq12d fveq2d breq1d cbvralv sylib wph vy vz vv
      vu vt cA cB cC cD c1 cF vw cA cc0 cmpt vr rmestnum.e c1 crp wcel wph 1rp
      a1i rmestnum.n wph vw cA vr rmestnum.a rmestnum.0 rmzeron rmmbesti mpd
      vz cv cc cF cdv co cfv vz cv cc vw cA cc0 cmpt cdv co cfv cmin co cabs
      cfv cC c1 cmul co clt wbr vx cv cc cF cdv co cfv vx cv cc vw cA cc0 cmpt
      cdv co cfv cmin co cabs cfv cC c1 cmul co clt wbr vz vx cB vz cv vx cv
      wceq vz cv cc cF cdv co cfv vz cv cc vw cA cc0 cmpt cdv co cfv cmin co
      cabs cfv vx cv cc cF cdv co cfv vx cv cc vw cA cc0 cmpt cdv co cfv cmin
      co cabs cfv cC c1 cmul co clt vz cv vx cv wceq vz cv cc cF cdv co cfv vz
      cv cc vw cA cc0 cmpt cdv co cfv cmin co vx cv cc cF cdv co cfv vx cv cc
      vw cA cc0 cmpt cdv co cfv cmin co cabs vz cv vx cv wceq vz cv cc cF cdv
      co cfv vx cv cc cF cdv co cfv vz cv cc vw cA cc0 cmpt cdv co cfv vx cv
      cc vw cA cc0 cmpt cdv co cfv cmin vz cv vx cv cc cF cdv co fveq2 vz cv
      vx cv cc vw cA cc0 cmpt cdv co fveq2 oveq12d fveq2d breq1d cbvralv sylib
      r19.21bi rmzerosub ralrimiva vx cv cc cF cdv co cfv cabs cfv cC cle wbr
      vz cv cc cF cdv co cfv cabs cfv cC cle wbr vx vz cB vx cv vz cv wceq vx
      cv cc cF cdv co cfv cabs cfv vz cv cc cF cdv co cfv cabs cfv cC cle vx
      cv vz cv wceq vx cv cc cF cdv co cfv vz cv cc cF cdv co cfv cabs vx cv
      vz cv cc cF cdv co fveq2 fveq2d breq1d cbvralv sylib $.
$}

${
  $d i A $.
  $d i B $.
  $d i C $.
  $d i D $.
  $d i F $.
  $d y A $.
  $d y B $.
  $d y C $.
  $d y D $.
  $d y F $.
  $d z A $.
  $d z B $.
  $d z C $.
  $d z D $.
  $d z F $.
  $d u A $.
  $d u B $.
  $d u C $.
  $d u D $.
  $d u F $.
  $d v A $.
  $d v B $.
  $d v C $.
  $d v D $.
  $d v F $.
  $d t A $.
  $d t B $.
  $d t C $.
  $d t D $.
  $d t F $.
  $d r A $.
  $d r B $.
  $d r C $.
  $d r D $.
  $d r F $.
  $d i y z u v t r $.
  $d i ph $.
  rmestseq.a $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmestseq.0 $e |- ( ph -> 0 e. A ) $.
  rmestseq.b $e |- ( ph -> B C_ A ) $.
  rmestseq.d $e |- ( ph -> D C_ A ) $.
  rmestseq.c $e |- ( ph -> C e. RR+ ) $.
  rmestseq.n $e |- ( ph -> F : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmestseq.e $e |- ( ph -> A. t e. RR+ A. u e. { r e. ( ( 0 ( ball ` ( abs o.
    - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } A. v e. { r
    e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom
    ( CC _D r ) ) } ( A. y e. D ( abs ` ( ( u ` y ) - ( v ` y ) ) ) < t -> A.
    z e. B ( abs ` ( ( ( CC _D u ) ` z ) - ( ( CC _D v ) ` z ) ) ) < ( C x. t
    ) ) ) $.
  $( The same constant works for all members of the sequence. $)
  rmestseq $p |- ( ph -> A. i e. NN A. z e. B ( abs ` ( ( CC _D ( F ` i ) ) `
    z ) ) <_ C ) $=
    wph vz cv cc vi cv cF cfv cdv co cfv cabs cfv cC cle wbr vz cB wral vi cn
      wph vi cv cn wcel wa vy vz vv vu vt cA cB cC cD vi cv cF cfv vr wph cA
      ccnfld ctopn cfv wcel vi cv cn wcel rmestseq.a adantr wph cc0 cA wcel vi
      cv cn wcel rmestseq.0 adantr wph cB cA wss vi cv cn wcel rmestseq.b
      adantr wph cD cA wss vi cv cn wcel rmestseq.d adantr wph cC crp wcel vi
      cv cn wcel rmestseq.c adantr wph vi cv cn wcel wa cn cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab vi cv cF wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv
      co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf
      vi cv cn wcel rmestseq.n adantr wph vi cv cn wcel simpr ffvelcdmd wph vy
      cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy cD wral
      vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin co cabs cfv cC
      vt cv cmul co clt wbr vz cB wral wi vv cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp wral vi cv cn wcel
      rmestseq.e adantr rmestnum ralrimiva $.
$}

${
  $d i A $.
  $d i B $.
  $d i F $.
  $d y A $.
  $d y B $.
  $d y F $.
  $d z A $.
  $d z B $.
  $d z F $.
  $d u A $.
  $d u B $.
  $d u F $.
  $d v A $.
  $d v B $.
  $d v F $.
  $d t A $.
  $d t B $.
  $d t F $.
  $d r A $.
  $d r B $.
  $d r F $.
  $d c A $.
  $d c B $.
  $d c F $.
  $d d A $.
  $d d B $.
  $d d F $.
  $d i y z u v t r c d $.
  $d i ph $.
  $d c ph $.
  $d d ph $.
  rmestcmp.a $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmestcmp.0 $e |- ( ph -> 0 e. A ) $.
  rmestcmp.b $e |- ( ph -> B C_ A ) $.
  rmestcmp.n $e |- ( ph -> F : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmestcmp.e $e |- ( ph -> E. d e. ~P A ( ( ( TopOpen ` CCfld ) |`t d ) e.
    Comp /\ E. c e. RR+ A. t e. RR+ A. u e. { r e. ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } A. v e. { r e.
    ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom (
    CC _D r ) ) } ( A. y e. d ( abs ` ( ( u ` y ) - ( v ` y ) ) ) < t -> A. z
    e. B ( abs ` ( ( ( CC _D u ) ` z ) - ( ( CC _D v ) ` z ) ) ) < ( c x. t )
    ) ) ) $.
  $( Eliminate the comparison compact set and retain the uniform bound. $)
  rmestcmp $p |- ( ph -> E. c e. RR+ A. i e. NN A. z e. B ( abs ` ( ( CC _D (
    F ` i ) ) ` z ) ) <_ c ) $=
    wph ccnfld ctopn cfv vd cv crest co ccmp wcel vy cv vu cv cfv vy cv vv cv
      cfv cmin co cabs cfv vt cv clt wbr vy vd cv wral vz cv cc vu cv cdv co
      cfv vz cv cc vv cv cdv co cfv cmin co cabs cfv vc cv vt cv cmul co clt
      wbr vz cB wral wi vv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vu cc0 vr cv
      cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co crab wral vt crp wral vc crp wrex wa vd cA cpw wrex vz
      cv cc vi cv cF cfv cdv co cfv cabs cfv vc cv cle wbr vz cB wral vi cn
      wral vc crp wrex rmestcmp.e wph ccnfld ctopn cfv vd cv crest co ccmp
      wcel vy cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy
      vd cv wral vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin co
      cabs cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp
      wral vc crp wrex wa vz cv cc vi cv cF cfv cdv co cfv cabs cfv vc cv cle
      wbr vz cB wral vi cn wral vc crp wrex vd cA cpw ccnfld ctopn cfv vd cv
      crest co ccmp wcel vy cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt
      cv clt wbr vy vd cv wral vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co
      cfv cmin co cabs cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wral vt crp wral vc crp wrex wa vy cv vu cv cfv vy cv vv cv cfv cmin co
      cabs cfv vt cv clt wbr vy vd cv wral vz cv cc vu cv cdv co cfv vz cv cc
      vv cv cdv co cfv cmin co cabs cfv vc cv vt cv cmul co clt wbr vz cB wral
      wi vv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab wral vu cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab wral vt crp wral vc crp wrex wph vd cv cA cpw wcel wa vz cv
      cc vi cv cF cfv cdv co cfv cabs cfv vc cv cle wbr vz cB wral vi cn wral
      vc crp wrex ccnfld ctopn cfv vd cv crest co ccmp wcel vy cv vu cv cfv vy
      cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy vd cv wral vz cv cc vu cv
      cdv co cfv vz cv cc vv cv cdv co cfv cmin co cabs cfv vc cv vt cv cmul
      co clt wbr vz cB wral wi vv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vu
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wral vt crp wral vc crp wrex simpr wph
      vd cv cA cpw wcel wa vy cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt
      cv clt wbr vy vd cv wral vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co
      cfv cmin co cabs cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wral vt crp wral vz cv cc vi cv cF cfv cdv co cfv cabs cfv vc cv cle wbr
      vz cB wral vi cn wral vc crp wph vd cv cA cpw wcel wa vc cv crp wcel vy
      cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy vd cv
      wral vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin co cabs
      cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp wral
      vz cv cc vi cv cF cfv cdv co cfv cabs cfv vc cv cle wbr vz cB wral vi cn
      wral wph vd cv cA cpw wcel wa vc cv crp wcel vy cv vu cv cfv vy cv vv cv
      cfv cmin co cabs cfv vt cv clt wbr vy vd cv wral vz cv cc vu cv cdv co
      cfv vz cv cc vv cv cdv co cfv cmin co cabs cfv vc cv vt cv cmul co clt
      wbr vz cB wral wi vv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vu cc0 vr cv
      cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co crab wral vt crp wral wa wa vy vz vv vu vt cA cB vc cv
      vd cv vi cF vr wph vd cv cA cpw wcel wa cA ccnfld ctopn cfv wcel vc cv
      crp wcel vy cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr
      vy vd cv wral vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin
      co cabs cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp
      wral wa wph cA ccnfld ctopn cfv wcel vd cv cA cpw wcel rmestcmp.a adantr
      adantr wph vd cv cA cpw wcel wa cc0 cA wcel vc cv crp wcel vy cv vu cv
      cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy vd cv wral vz cv
      cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin co cabs cfv vc cv vt
      cv cmul co clt wbr vz cB wral wi vv cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp wral wa wph cc0 cA
      wcel vd cv cA cpw wcel rmestcmp.0 adantr adantr wph vd cv cA cpw wcel wa
      cB cA wss vc cv crp wcel vy cv vu cv cfv vy cv vv cv cfv cmin co cabs
      cfv vt cv clt wbr vy vd cv wral vz cv cc vu cv cdv co cfv vz cv cc vv cv
      cdv co cfv cmin co cabs cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wral vt crp wral wa wph cB cA wss vd cv cA cpw wcel rmestcmp.b adantr
      adantr wph vd cv cA cpw wcel wa vd cv cA wss vc cv crp wcel vy cv vu cv
      cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy vd cv wral vz cv
      cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin co cabs cfv vc cv vt
      cv cmul co clt wbr vz cB wral wi vv cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp wral wa wph vd cv
      cA cpw wcel wa vd cv cA cpw wcel vd cv cA wss wph vd cv cA cpw wcel
      simpr vd cv cA elpwi syl adantr wph vd cv cA cpw wcel wa vc cv crp wcel
      vy cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy vd cv
      wral vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin co cabs
      cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp wral
      simprl wph vd cv cA cpw wcel wa cn cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF
      wf vc cv crp wcel vy cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt cv
      clt wbr vy vd cv wral vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co
      cfv cmin co cabs cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wral vt crp wral wa wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf vd cv
      cA cpw wcel rmestcmp.n adantr adantr wph vd cv cA cpw wcel wa vc cv crp
      wcel vy cv vu cv cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy
      vd cv wral vz cv cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin co
      cabs cfv vc cv vt cv cmul co clt wbr vz cB wral wi vv cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp
      wral simprr rmestseq expr reximdva syl5 rexlimdva mpd $.
$}

${
  $d i A $.
  $d i F $.
  $d y A $.
  $d y F $.
  $d z A $.
  $d z F $.
  $d u A $.
  $d u F $.
  $d v A $.
  $d v F $.
  $d t A $.
  $d t F $.
  $d r A $.
  $d r F $.
  $d c A $.
  $d c F $.
  $d d A $.
  $d d F $.
  $d b A $.
  $d b F $.
  $d i y z u v t r c d b $.
  $d i ph $.
  $d c ph $.
  $d d ph $.
  $d b ph $.
  rmest.a $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmest.0 $e |- ( ph -> 0 e. A ) $.
  rmest.n $e |- ( ph -> F : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmest.e $e |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp
    -> E. d e. ~P A ( ( ( TopOpen ` CCfld ) |`t d ) e. Comp /\ E. c e. RR+ A.
    t e. RR+ A. u e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r `
    0 ) = 0 /\ A C_ dom ( CC _D r ) ) } A. v e. { r e. ( ( 0 ( ball ` ( abs o.
    - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ( A. y e. d
    ( abs ` ( ( u ` y ) - ( v ` y ) ) ) < t -> A. z e. b ( abs ` ( ( ( CC _D u
    ) ` z ) - ( ( CC _D v ) ` z ) ) ) < ( c x. t ) ) ) ) ) $.
  $( A compact-set derivative-difference estimate gives the uniform bounds
    needed for local equicontinuity. $)
  rmest $p |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp ->
    E. c e. RR+ A. i e. NN A. z e. b ( abs ` ( ( CC _D ( F ` i ) ) ` z ) ) <_
    c ) ) $=
    wph ccnfld ctopn cfv vb cv crest co ccmp wcel vz cv cc vi cv cF cfv cdv co
      cfv cabs cfv vc cv cle wbr vz vb cv wral vi cn wral vc crp wrex wi vb cA
      cpw wph vb cv cA cpw wcel wa ccnfld ctopn cfv vb cv crest co ccmp wcel
      vz cv cc vi cv cF cfv cdv co cfv cabs cfv vc cv cle wbr vz vb cv wral vi
      cn wral vc crp wrex wph vb cv cA cpw wcel wa ccnfld ctopn cfv vb cv
      crest co ccmp wcel wa vy vz vv vu vt cA vb cv vi cF vr vc vd wph vb cv
      cA cpw wcel wa cA ccnfld ctopn cfv wcel ccnfld ctopn cfv vb cv crest co
      ccmp wcel wph cA ccnfld ctopn cfv wcel vb cv cA cpw wcel rmest.a adantr
      adantr wph vb cv cA cpw wcel wa cc0 cA wcel ccnfld ctopn cfv vb cv crest
      co ccmp wcel wph cc0 cA wcel vb cv cA cpw wcel rmest.0 adantr adantr wph
      vb cv cA cpw wcel wa vb cv cA wss ccnfld ctopn cfv vb cv crest co ccmp
      wcel wph vb cv cA cpw wcel wa vb cv cA cpw wcel vb cv cA wss wph vb cv
      cA cpw wcel simpr vb cv cA elpwi syl adantr wph vb cv cA cpw wcel wa cn
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab cF wf ccnfld ctopn cfv vb cv crest co
      ccmp wcel wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf vb cv cA cpw wcel
      rmest.n adantr adantr wph vb cv cA cpw wcel wa ccnfld ctopn cfv vb cv
      crest co ccmp wcel ccnfld ctopn cfv vd cv crest co ccmp wcel vy cv vu cv
      cfv vy cv vv cv cfv cmin co cabs cfv vt cv clt wbr vy vd cv wral vz cv
      cc vu cv cdv co cfv vz cv cc vv cv cdv co cfv cmin co cabs cfv vc cv vt
      cv cmul co clt wbr vz vb cv wral wi vv cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wral vu cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab wral vt crp wral vc crp wrex
      wa vd cA cpw wrex wph ccnfld ctopn cfv vb cv crest co ccmp wcel ccnfld
      ctopn cfv vd cv crest co ccmp wcel vy cv vu cv cfv vy cv vv cv cfv cmin
      co cabs cfv vt cv clt wbr vy vd cv wral vz cv cc vu cv cdv co cfv vz cv
      cc vv cv cdv co cfv cmin co cabs cfv vc cv vt cv cmul co clt wbr vz vb
      cv wral wi vv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wral vu cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co crab wral vt crp wral vc crp wrex wa vd cA cpw wrex wi vb
      cA cpw rmest.e r19.21bi imp rmestcmp ex ralrimiva $.
$}
