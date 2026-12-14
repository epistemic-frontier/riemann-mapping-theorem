${
  $d x ph $.
  $d x X $.
  rmblp.op $e |- ( ph -> X e. ( TopOpen ` CCfld ) ) $.
  rmblp.a $e |- ( ( ph /\ x e. X ) -> A e. CC ) $.
  rmblp.d $e |- ( ( ph /\ x e. X ) -> D e. CC ) $.
  rmblp.der $e |- ( ph -> ( CC _D ( x e. X |-> A ) ) = ( x e. X |-> D ) ) $.
  $( Product rule for a holomorphic factor multiplied by the coordinate. $)
  rmblpdv $p |- ( ph -> ( CC _D ( x e. X |-> ( x x. A ) ) ) = ( x e. X |-> ( (
    1 x. A ) + ( D x. x ) ) ) ) $=
    wph vx vx cv c1 cA cD cc cc cc cX cc cr cc cpr wcel wph cnelprrecn a1i wph
      cX cc vx cv wph cc cX cc cr cc cpr wcel wph cnelprrecn a1i wph cX ccnfld
      ctopn cfv ccnfld ctopn cfv cc crest co rmblp.op ccnfld ctopn cfv ctop
      wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrrdi dvdmsscn sselda wph vx cv cX wcel wa 1cnd wph vx cX cc
      cc cr cc cpr wcel wph cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld
      ctopn cfv cc crest co rmblp.op ccnfld ctopn cfv ctop wcel ccnfld ctopn
      cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi
      dvmptidg rmblp.a rmblp.d rmblp.der dvmptmul $.
  $( The product is holomorphic on the same open set. $)
  rmblpdm $p |- ( ph -> dom ( CC _D ( x e. X |-> ( x x. A ) ) ) = X ) $=
    wph cc vx cX vx cv cA cmul co cmpt cdv co cdm vx cX c1 cA cmul co cD vx cv
      cmul co caddc co cmpt cdm cX wph cc vx cX vx cv cA cmul co cmpt cdv co
      vx cX c1 cA cmul co cD vx cv cmul co caddc co cmpt wph vx cA cD cX
      rmblp.op rmblp.a rmblp.d rmblp.der rmblpdv dmeqd wph vx vx cX c1 cA cmul
      co cD vx cv cmul co caddc co cmpt cX c1 cA cmul co cD vx cv cmul co
      caddc co cc vx cX c1 cA cmul co cD vx cv cmul co caddc co cmpt eqid wph
      vx cv cX wcel wa c1 cA cmul co cD vx cv cmul co wph vx cv cX wcel wa c1
      cA wph vx cv cX wcel wa 1cnd rmblp.a mulcld wph vx cv cX wcel wa cD vx
      cv rmblp.d wph cX cc vx cv wph cc cX cc cr cc cpr wcel wph cnelprrecn
      a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmblp.op ccnfld
      ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrrdi dvdmsscn sselda mulcld addcld dmmptd
      eqtrd $.
  $d x T $.
  rmblp.0 $e |- ( ph -> 0 e. X ) $.
  rmblp.t $e |- ( ph -> T e. CC ) $.
  rmblp.e $e |- ( ( ph /\ x = 0 ) -> A = T ) $.
  $( At zero the complex derivative of the product is the value of its second
    factor. $)
  rmblpv $p |- ( ph -> ( ( CC _D ( x e. X |-> ( x x. A ) ) ) ` 0 ) = T ) $=
    wph vx cc0 c1 cA cmul co cD vx cv cmul co caddc co cT cX cc vx cX vx cv cA
      cmul co cmpt cdv co cc wph vx cA cD cX rmblp.op rmblp.a rmblp.d
      rmblp.der rmblpdv wph vx cv cc0 wceq wa c1 cA cmul co cD vx cv cmul co
      caddc co cT cc0 caddc co cT wph vx cv cc0 wceq wa c1 cA cmul co cT cD vx
      cv cmul co cc0 caddc wph vx cv cc0 wceq wa c1 cA cmul co c1 cT cmul co
      cT wph vx cv cc0 wceq wa cA cT c1 cmul rmblp.e oveq2d wph vx cv cc0 wceq
      wa cT wph cT cc wcel vx cv cc0 wceq rmblp.t adantr mullidd eqtrd wph vx
      cv cc0 wceq wa cD vx cv cmul co cD cc0 cmul co cc0 wph vx cv cc0 wceq wa
      vx cv cc0 cD cmul wph vx cv cc0 wceq simpr oveq2d wph vx cv cc0 wceq wa
      cD wph vx cv cc0 wceq wa wph vx cv cX wcel cD cc wcel wph vx cv cc0 wceq
      simpl wph vx cv cc0 wceq wa vx cv cc0 cX wph vx cv cc0 wceq simpr wph
      cc0 cX wcel vx cv cc0 wceq rmblp.0 adantr eqeltrd rmblp.d syl2anc mul01d
      eqtrd oveq12d wph vx cv cc0 wceq wa cT wph cT cc wcel vx cv cc0 wceq
      rmblp.t adantr addridd eqtrd rmblp.0 rmblp.t fvmptd $.
$}

${
  $d x ph $.
  $d x X $.
  $d x T $.
  $d x C $.
  rmblq.1 $e |- ( ph -> X e. ( TopOpen ` CCfld ) ) $.
  rmblq.2 $e |- ( ph -> T e. RR ) $.
  rmblq.3 $e |- ( ph -> C e. CC ) $.
  rmblq.nz $e |- ( ( ph /\ x e. X ) -> ( 1 - ( T x. ( C x. x ) ) ) =/= 0 ) $.
  $( The numerator is affine on any open set. $)
  rmblndv $p |- ( ph -> ( CC _D ( x e. X |-> ( T - ( C x. x ) ) ) ) = ( x e. X
    |-> ( 0 - ( C x. 1 ) ) ) ) $=
    wph vx cT cc0 cC vx cv cmul co cC c1 cmul co cc cc cc cX cc cr cc cpr wcel
      wph cnelprrecn a1i wph cT cc wcel vx cv cX wcel wph cT rmblq.2 recnd
      adantr wph vx cv cX wcel wa 0cnd wph vx cX cT cc cc cr cc cpr wcel wph
      cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi wph cT rmblq.2 recnd
      dvmptconst wph vx cv cX wcel wa cC vx cv wph cC cc wcel vx cv cX wcel
      rmblq.3 adantr wph cX cc vx cv wph cc cX cc cr cc cpr wcel wph
      cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda mulcld
      wph vx cv cX wcel wa cC c1 wph cC cc wcel vx cv cX wcel rmblq.3 adantr
      wph vx cv cX wcel wa 1cnd mulcld wph vx vx cv c1 cC cc cc cX cc cr cc
      cpr wcel wph cnelprrecn a1i wph cX cc vx cv wph cc cX cc cr cc cpr wcel
      wph cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda wph vx
      cv cX wcel wa 1cnd wph vx cX cc cc cr cc cpr wcel wph cnelprrecn a1i wph
      cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmblq.1 ccnfld ctopn
      cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrrdi dvmptidg rmblq.3 dvmptcmul dvmptsub $.
  $( Derivative of the affine denominator before applying the quotient rule.
    $)
  rmblddv $p |- ( ph -> ( CC _D ( x e. X |-> ( 1 - ( T x. ( C x. x ) ) ) ) ) =
    ( x e. X |-> ( 0 - ( T x. ( C x. 1 ) ) ) ) ) $=
    wph vx c1 cc0 cT cC vx cv cmul co cmul co cT cC c1 cmul co cmul co cc cc
      cc cX cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cX wcel wa 1cnd wph
      vx cv cX wcel wa 0cnd wph vx cX c1 cc cc cr cc cpr wcel wph cnelprrecn
      a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmblq.1 ccnfld
      ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrrdi wph 1cnd dvmptconst wph vx cv cX wcel wa
      cT cC vx cv cmul co wph cT cc wcel vx cv cX wcel wph cT rmblq.2 recnd
      adantr wph vx cv cX wcel wa cC vx cv wph cC cc wcel vx cv cX wcel
      rmblq.3 adantr wph cX cc vx cv wph cc cX cc cr cc cpr wcel wph
      cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda mulcld
      mulcld wph vx cv cX wcel wa cT cC c1 cmul co wph cT cc wcel vx cv cX
      wcel wph cT rmblq.2 recnd adantr wph vx cv cX wcel wa cC c1 wph cC cc
      wcel vx cv cX wcel rmblq.3 adantr wph vx cv cX wcel wa 1cnd mulcld
      mulcld wph vx cC vx cv cmul co cC c1 cmul co cT cc cc cX cc cr cc cpr
      wcel wph cnelprrecn a1i wph vx cv cX wcel wa cC vx cv wph cC cc wcel vx
      cv cX wcel rmblq.3 adantr wph cX cc vx cv wph cc cX cc cr cc cpr wcel
      wph cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda mulcld
      wph vx cv cX wcel wa cC c1 wph cC cc wcel vx cv cX wcel rmblq.3 adantr
      wph vx cv cX wcel wa 1cnd mulcld wph vx vx cv c1 cC cc cc cX cc cr cc
      cpr wcel wph cnelprrecn a1i wph cX cc vx cv wph cc cX cc cr cc cpr wcel
      wph cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda wph vx
      cv cX wcel wa 1cnd wph vx cX cc cc cr cc cpr wcel wph cnelprrecn a1i wph
      cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmblq.1 ccnfld ctopn
      cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrrdi dvmptidg rmblq.3 dvmptcmul wph cT
      rmblq.2 recnd dvmptcmul dvmptsub $.
  $( Complex derivative of the rotated disk factor on any open set avoiding
    its pole. $)
  rmblqdv $p |- ( ph -> ( CC _D ( x e. X |-> ( ( T - ( C x. x ) ) / ( 1 - ( T
    x. ( C x. x ) ) ) ) ) ) = ( x e. X |-> ( ( ( ( 0 - ( C x. 1 ) ) x. ( 1 - (
    T x. ( C x. x ) ) ) ) - ( ( 0 - ( T x. ( C x. 1 ) ) ) x. ( T - ( C x. x )
    ) ) ) / ( ( 1 - ( T x. ( C x. x ) ) ) ^ 2 ) ) ) ) $=
    wph vx cT cC vx cv cmul co cmin co cc0 cC c1 cmul co cmin co c1 cT cC vx
      cv cmul co cmul co cmin co cc0 cT cC c1 cmul co cmul co cmin co cc cc cX
      cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cX wcel wa cT cC vx cv
      cmul co wph cT cc wcel vx cv cX wcel wph cT rmblq.2 recnd adantr wph vx
      cv cX wcel wa cC vx cv wph cC cc wcel vx cv cX wcel rmblq.3 adantr wph
      cX cc vx cv wph cc cX cc cr cc cpr wcel wph cnelprrecn a1i wph cX ccnfld
      ctopn cfv ccnfld ctopn cfv cc crest co rmblq.1 ccnfld ctopn cfv ctop
      wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrrdi dvdmsscn sselda mulcld subcld wph vx cv cX wcel wa cc0
      cC c1 cmul co wph vx cv cX wcel wa 0cnd wph vx cv cX wcel wa cC c1 wph
      cC cc wcel vx cv cX wcel rmblq.3 adantr wph vx cv cX wcel wa 1cnd mulcld
      subcld wph vx cC cT cX rmblq.1 rmblq.2 rmblq.3 rmblq.nz rmblndv wph vx
      cv cX wcel wa c1 cT cC vx cv cmul co cmul co cmin co cc cc0 wph vx cv cX
      wcel wa c1 cT cC vx cv cmul co cmul co wph vx cv cX wcel wa 1cnd wph vx
      cv cX wcel wa cT cC vx cv cmul co wph cT cc wcel vx cv cX wcel wph cT
      rmblq.2 recnd adantr wph vx cv cX wcel wa cC vx cv wph cC cc wcel vx cv
      cX wcel rmblq.3 adantr wph cX cc vx cv wph cc cX cc cr cc cpr wcel wph
      cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda mulcld
      mulcld subcld rmblq.nz eldifsnd wph vx cv cX wcel wa cc0 cT cC c1 cmul
      co cmul co wph vx cv cX wcel wa 0cnd wph vx cv cX wcel wa cT cC c1 cmul
      co wph cT cc wcel vx cv cX wcel wph cT rmblq.2 recnd adantr wph vx cv cX
      wcel wa cC c1 wph cC cc wcel vx cv cX wcel rmblq.3 adantr wph vx cv cX
      wcel wa 1cnd mulcld mulcld subcld wph vx cC cT cX rmblq.1 rmblq.2
      rmblq.3 rmblq.nz rmblddv dvmptdiv $.
  $( The rotated disk factor is complex wherever its denominator does not
    vanish. $)
  rmblqcl $p |- ( ( ph /\ x e. X ) -> ( ( T - ( C x. x ) ) / ( 1 - ( T x. ( C
    x. x ) ) ) ) e. CC ) $=
    wph vx cv cX wcel wa cT cC vx cv cmul co cmin co c1 cT cC vx cv cmul co
      cmul co cmin co wph vx cv cX wcel wa cT cC vx cv cmul co wph cT cc wcel
      vx cv cX wcel wph cT rmblq.2 recnd adantr wph vx cv cX wcel wa cC vx cv
      wph cC cc wcel vx cv cX wcel rmblq.3 adantr wph cX cc vx cv wph cc cX cc
      cr cc cpr wcel wph cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn
      cfv cc crest co rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc
      crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cnfldtop ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi
      dvdmsscn sselda mulcld subcld wph vx cv cX wcel wa c1 cT cC vx cv cmul
      co cmul co wph vx cv cX wcel wa 1cnd wph vx cv cX wcel wa cT cC vx cv
      cmul co wph cT cc wcel vx cv cX wcel wph cT rmblq.2 recnd adantr wph vx
      cv cX wcel wa cC vx cv wph cC cc wcel vx cv cX wcel rmblq.3 adantr wph
      cX cc vx cv wph cc cX cc cr cc cpr wcel wph cnelprrecn a1i wph cX ccnfld
      ctopn cfv ccnfld ctopn cfv cc crest co rmblq.1 ccnfld ctopn cfv ctop
      wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrrdi dvdmsscn sselda mulcld mulcld subcld rmblq.nz divcld $.
  $( The quotient rule gives a complex value at every point of that set. $)
  rmblqdcl $p |- ( ( ph /\ x e. X ) -> ( ( ( ( 0 - ( C x. 1 ) ) x. ( 1 - ( T
    x. ( C x. x ) ) ) ) - ( ( 0 - ( T x. ( C x. 1 ) ) ) x. ( T - ( C x. x ) )
    ) ) / ( ( 1 - ( T x. ( C x. x ) ) ) ^ 2 ) ) e. CC ) $=
    wph vx cv cX wcel wa cc0 cC c1 cmul co cmin co c1 cT cC vx cv cmul co cmul
      co cmin co cmul co cc0 cT cC c1 cmul co cmul co cmin co cT cC vx cv cmul
      co cmin co cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co c2
      cexp co wph vx cv cX wcel wa cc0 cC c1 cmul co cmin co c1 cT cC vx cv
      cmul co cmul co cmin co cmul co cc0 cT cC c1 cmul co cmul co cmin co cT
      cC vx cv cmul co cmin co cmul co wph vx cv cX wcel wa cc0 cC c1 cmul co
      cmin co c1 cT cC vx cv cmul co cmul co cmin co wph vx cv cX wcel wa cc0
      cC c1 cmul co wph vx cv cX wcel wa 0cnd wph vx cv cX wcel wa cC c1 wph
      cC cc wcel vx cv cX wcel rmblq.3 adantr wph vx cv cX wcel wa 1cnd mulcld
      subcld wph vx cv cX wcel wa c1 cT cC vx cv cmul co cmul co wph vx cv cX
      wcel wa 1cnd wph vx cv cX wcel wa cT cC vx cv cmul co wph cT cc wcel vx
      cv cX wcel wph cT rmblq.2 recnd adantr wph vx cv cX wcel wa cC vx cv wph
      cC cc wcel vx cv cX wcel rmblq.3 adantr wph cX cc vx cv wph cc cX cc cr
      cc cpr wcel wph cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv
      cc crest co rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest
      co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop
      ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda
      mulcld mulcld subcld mulcld wph vx cv cX wcel wa cc0 cT cC c1 cmul co
      cmul co cmin co cT cC vx cv cmul co cmin co wph vx cv cX wcel wa cc0 cT
      cC c1 cmul co cmul co wph vx cv cX wcel wa 0cnd wph vx cv cX wcel wa cT
      cC c1 cmul co wph cT cc wcel vx cv cX wcel wph cT rmblq.2 recnd adantr
      wph vx cv cX wcel wa cC c1 wph cC cc wcel vx cv cX wcel rmblq.3 adantr
      wph vx cv cX wcel wa 1cnd mulcld mulcld subcld wph vx cv cX wcel wa cT
      cC vx cv cmul co wph cT cc wcel vx cv cX wcel wph cT rmblq.2 recnd
      adantr wph vx cv cX wcel wa cC vx cv wph cC cc wcel vx cv cX wcel
      rmblq.3 adantr wph cX cc vx cv wph cc cX cc cr cc cpr wcel wph
      cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda mulcld
      subcld mulcld subcld wph vx cv cX wcel wa c1 cT cC vx cv cmul co cmul co
      cmin co wph vx cv cX wcel wa c1 cT cC vx cv cmul co cmul co wph vx cv cX
      wcel wa 1cnd wph vx cv cX wcel wa cT cC vx cv cmul co wph cT cc wcel vx
      cv cX wcel wph cT rmblq.2 recnd adantr wph vx cv cX wcel wa cC vx cv wph
      cC cc wcel vx cv cX wcel rmblq.3 adantr wph cX cc vx cv wph cc cX cc cr
      cc cpr wcel wph cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv
      cc crest co rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest
      co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop
      ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda
      mulcld mulcld subcld sqcld wph vx cv cX wcel wa c1 cT cC vx cv cmul co
      cmul co cmin co c2 cexp co cc0 wne c1 cT cC vx cv cmul co cmul co cmin
      co cc0 wne rmblq.nz wph vx cv cX wcel wa c1 cT cC vx cv cmul co cmul co
      cmin co cc wcel c1 cT cC vx cv cmul co cmul co cmin co c2 cexp co cc0
      wne c1 cT cC vx cv cmul co cmul co cmin co cc0 wne wb wph vx cv cX wcel
      wa c1 cT cC vx cv cmul co cmul co wph vx cv cX wcel wa 1cnd wph vx cv cX
      wcel wa cT cC vx cv cmul co wph cT cc wcel vx cv cX wcel wph cT rmblq.2
      recnd adantr wph vx cv cX wcel wa cC vx cv wph cC cc wcel vx cv cX wcel
      rmblq.3 adantr wph cX cc vx cv wph cc cX cc cr cc cpr wcel wph
      cnelprrecn a1i wph cX ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmblq.1 ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi dvdmsscn sselda mulcld
      mulcld subcld c1 cT cC vx cv cmul co cmul co cmin co sqne0 syl mpbird
      divcld $.
  $( The correction is holomorphic on any open set avoiding the pole. $)
  rmblhdm $p |- ( ph -> dom ( CC _D ( x e. X |-> ( x x. ( ( T - ( C x. x ) ) /
    ( 1 - ( T x. ( C x. x ) ) ) ) ) ) ) = X ) $=
    wph vx cT cC vx cv cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co
      cdiv co cc0 cC c1 cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co
      cmul co cc0 cT cC c1 cmul co cmul co cmin co cT cC vx cv cmul co cmin co
      cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co c2 cexp co cdiv
      co cX rmblq.1 wph vx cC cT cX rmblq.1 rmblq.2 rmblq.3 rmblq.nz rmblqcl
      wph vx cC cT cX rmblq.1 rmblq.2 rmblq.3 rmblq.nz rmblqdcl wph vx cC cT
      cX rmblq.1 rmblq.2 rmblq.3 rmblq.nz rmblqdv rmblpdm $.
  rmblq.0 $e |- ( ph -> 0 e. X ) $.
  $( On such an open neighborhood the derivative at zero is the real parameter
    T. $)
  rmblhdv $p |- ( ph -> ( ( CC _D ( x e. X |-> ( x x. ( ( T - ( C x. x ) ) / (
    1 - ( T x. ( C x. x ) ) ) ) ) ) ) ` 0 ) = T ) $=
    wph vx cT cC vx cv cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co
      cdiv co cc0 cC c1 cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co
      cmul co cc0 cT cC c1 cmul co cmul co cmin co cT cC vx cv cmul co cmin co
      cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co c2 cexp co cdiv
      co cT cX rmblq.1 wph vx cC cT cX rmblq.1 rmblq.2 rmblq.3 rmblq.nz
      rmblqcl wph vx cC cT cX rmblq.1 rmblq.2 rmblq.3 rmblq.nz rmblqdcl wph vx
      cC cT cX rmblq.1 rmblq.2 rmblq.3 rmblq.nz rmblqdv rmblq.0 wph cT rmblq.2
      recnd wph vx cv cc0 wceq wa cT cC vx cv cmul co cmin co c1 cT cC vx cv
      cmul co cmul co cmin co cdiv co cT cc0 cmin co c1 cT cc0 cmul co cmin co
      cdiv co cT wph vx cv cc0 wceq wa cT cC vx cv cmul co cmin co cT cc0 cmin
      co c1 cT cC vx cv cmul co cmul co cmin co c1 cT cc0 cmul co cmin co cdiv
      wph vx cv cc0 wceq wa cC vx cv cmul co cc0 cT cmin wph vx cv cc0 wceq wa
      cC vx cv cmul co cC cc0 cmul co cc0 wph vx cv cc0 wceq wa vx cv cc0 cC
      cmul wph vx cv cc0 wceq simpr oveq2d wph vx cv cc0 wceq wa cC wph cC cc
      wcel vx cv cc0 wceq rmblq.3 adantr mul01d eqtrd oveq2d wph vx cv cc0
      wceq wa cT cC vx cv cmul co cmul co cT cc0 cmul co c1 cmin wph vx cv cc0
      wceq wa cC vx cv cmul co cc0 cT cmul wph vx cv cc0 wceq wa cC vx cv cmul
      co cC cc0 cmul co cc0 wph vx cv cc0 wceq wa vx cv cc0 cC cmul wph vx cv
      cc0 wceq simpr oveq2d wph vx cv cc0 wceq wa cC wph cC cc wcel vx cv cc0
      wceq rmblq.3 adantr mul01d eqtrd oveq2d oveq2d oveq12d wph vx cv cc0
      wceq wa cT wph cT cr wcel vx cv cc0 wceq rmblq.2 adantr rmmb0 eqtrd
      rmblpv $.
$}

${
  $d x ph $.
  $d x T $.
  $d x C $.
  rmblfn.1 $e |- ( ph -> T e. RR ) $.
  rmblfn.2 $e |- ( ph -> 0 <_ T ) $.
  rmblfn.3 $e |- ( ph -> T < 1 ) $.
  rmblfn.4 $e |- ( ph -> C e. CC ) $.
  rmblfn.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( No pole of the rotated factor lies in the open disk. $)
  rmblfnnz $p |- ( ( ph /\ x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) -> ( 1 - ( T
    x. ( C x. x ) ) ) =/= 0 ) $=
    wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT cC vx cv cmul co wph
      cT cr wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.1 adantr
      wph cc0 cT cle wbr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.2
      adantr wph cT c1 clt wbr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      rmblfn.3 adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cC vx
      cv wph cC cc wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.4
      adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel vx cv cc wcel wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel simpr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cc wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel simplbi syl mulcld
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cC vx cv wph cC cc
      wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.4 adantr wph cC
      cabs cfv c1 wceq vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.5
      adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel vx cv cc wcel wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel simpr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cc wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel simplbi syl wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel vx cv cabs cfv c1 clt wbr wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel simpr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cc wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel simprbi syl
      rmblrtlt rmmbden $.
  $( The Blaschke correction as a function from the open unit disk into
    itself. $)
  rmblf $p |- ( ph -> ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( x x. ( ( T
    - ( C x. x ) ) / ( 1 - ( T x. ( C x. x ) ) ) ) ) ) : ( 0 ( ball ` ( abs o.
    - ) ) 1 ) --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph vx cc0 c1 cabs cmin ccom cbl cfv co vx cv cT cC vx cv cmul co cmin co
      c1 cT cC vx cv cmul co cmul co cmin co cdiv co cmul co cc0 c1 cabs cmin
      ccom cbl cfv co wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv
      cT cC vx cv cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co cdiv
      co cmul co cc wcel vx cv cT cC vx cv cmul co cmin co c1 cT cC vx cv cmul
      co cmul co cmin co cdiv co cmul co cabs cfv c1 clt wbr vx cv cT cC vx cv
      cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin co cdiv co cmul co
      cc0 c1 cabs cmin ccom cbl cfv co wcel wph vx cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa cC cT vx cv wph cT cr wcel vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel rmblfn.1 adantr wph cc0 cT cle wbr vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel rmblfn.2 adantr wph cT c1 clt wbr vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.3 adantr wph cC cc wcel vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.4 adantr wph cC cabs cfv
      c1 wceq vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.5 adantr wph
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vx cv cc wcel wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel simpr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cc
      wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel simplbi syl wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel vx cv cabs cfv c1 clt wbr wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel simpr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cc
      wcel vx cv cabs cfv c1 clt wbr vx cv rmdkbel simprbi syl rmblcl wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cC cT vx cv wph cT cr wcel
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.1 adantr wph cc0 cT
      cle wbr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.2 adantr wph
      cT c1 clt wbr vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmblfn.3
      adantr wph cC cc wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      rmblfn.4 adantr wph cC cabs cfv c1 wceq vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel rmblfn.5 adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cc wcel wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr vx cv
      rmdkbel simplbi syl wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cabs cfv c1 clt wbr
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr vx cv
      rmdkbel simprbi syl rmbldisk vx cv cT cC vx cv cmul co cmin co c1 cT cC
      vx cv cmul co cmul co cmin co cdiv co cmul co rmdkbel sylanbrc fmpttd $.
  $( Its domain of complex differentiability is the entire open unit disk. $)
  rmbldm $p |- ( ph -> dom ( CC _D ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |->
    ( x x. ( ( T - ( C x. x ) ) / ( 1 - ( T x. ( C x. x ) ) ) ) ) ) ) = ( 0 (
    ball ` ( abs o. - ) ) 1 ) ) $=
    wph vx cC cT cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl
      cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmblfn.1 rmblfn.4 wph vx cC
      cT rmblfn.1 rmblfn.2 rmblfn.3 rmblfn.4 rmblfn.5 rmblfnnz rmblhdm $.
  $( Holomorphicity in the domain-inclusion form. $)
  rmblhol $p |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D ( x e.
    ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( x x. ( ( T - ( C x. x ) ) / ( 1 - (
    T x. ( C x. x ) ) ) ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cc
      vx cc0 c1 cabs cmin ccom cbl cfv co vx cv cT cC vx cv cmul co cmin co c1
      cT cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cdv co cdm cc0
      c1 cabs cmin ccom cbl cfv co ssid wph vx cC cT rmblfn.1 rmblfn.2
      rmblfn.3 rmblfn.4 rmblfn.5 rmbldm sseqtrrid $.
  $( The complex derivative at the origin equals the parameter T. $)
  rmbldv $p |- ( ph -> ( ( CC _D ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> (
    x x. ( ( T - ( C x. x ) ) / ( 1 - ( T x. ( C x. x ) ) ) ) ) ) ) ` 0 ) = T
    ) $=
    wph vx cC cT cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl
      cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmblfn.1 rmblfn.4 wph vx cC
      cT rmblfn.1 rmblfn.2 rmblfn.3 rmblfn.4 rmblfn.5 rmblfnnz cc0 cc0 c1 cabs
      cmin ccom cbl cfv co wcel wph rmdkb0 a1i rmblhdv $.
  $d x Z $.
  rmblfn.z $e |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( Pointwise formula for evaluation of the disk self-map. $)
  rmblfv $p |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( x x. ( (
    T - ( C x. x ) ) / ( 1 - ( T x. ( C x. x ) ) ) ) ) ) ` Z ) = ( Z x. ( ( T
    - ( C x. Z ) ) / ( 1 - ( T x. ( C x. Z ) ) ) ) ) ) $=
    wph vx cZ vx cv cT cC vx cv cmul co cmin co c1 cT cC vx cv cmul co cmul co
      cmin co cdiv co cmul co cZ cT cC cZ cmul co cmin co c1 cT cC cZ cmul co
      cmul co cmin co cdiv co cmul co cc0 c1 cabs cmin ccom cbl cfv co vx cc0
      c1 cabs cmin ccom cbl cfv co vx cv cT cC vx cv cmul co cmin co c1 cT cC
      vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cc vx cc0 c1 cabs
      cmin ccom cbl cfv co vx cv cT cC vx cv cmul co cmin co c1 cT cC vx cv
      cmul co cmul co cmin co cdiv co cmul co cmpt eqid wph vx cv cZ wceq wa
      vx cv cZ cT cC vx cv cmul co cmin co c1 cT cC vx cv cmul co cmul co cmin
      co cdiv co cT cC cZ cmul co cmin co c1 cT cC cZ cmul co cmul co cmin co
      cdiv co cmul wph vx cv cZ wceq simpr wph vx cv cZ wceq wa cT cC vx cv
      cmul co cmin co cT cC cZ cmul co cmin co c1 cT cC vx cv cmul co cmul co
      cmin co c1 cT cC cZ cmul co cmul co cmin co cdiv wph vx cv cZ wceq wa cC
      vx cv cmul co cC cZ cmul co cT cmin wph vx cv cZ wceq wa vx cv cZ cC
      cmul wph vx cv cZ wceq simpr oveq2d oveq2d wph vx cv cZ wceq wa cT cC vx
      cv cmul co cmul co cT cC cZ cmul co cmul co c1 cmin wph vx cv cZ wceq wa
      cC vx cv cmul co cC cZ cmul co cT cmul wph vx cv cZ wceq wa vx cv cZ cC
      cmul wph vx cv cZ wceq simpr oveq2d oveq2d oveq2d oveq12d oveq12d
      rmblfn.z wph cC cT cZ rmblfn.1 rmblfn.2 rmblfn.3 rmblfn.4 rmblfn.5 wph
      cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel rmblfn.z cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr cZ
      rmdkbel simplbi syl wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cabs
      cfv c1 clt wbr rmblfn.z cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc
      wcel cZ cabs cfv c1 clt wbr cZ rmdkbel simprbi syl rmblcl fvmptd2 $.
$}

${
  $d x ph $.
  $d x T $.
  $d x C $.
  rmblfn0.1 $e |- ( ph -> T e. RR ) $.
  rmblfn0.2 $e |- ( ph -> 0 <_ T ) $.
  rmblfn0.3 $e |- ( ph -> T < 1 ) $.
  rmblfn0.4 $e |- ( ph -> C e. CC ) $.
  rmblfn0.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( The disk self-map fixes the origin. $)
  rmblfv0 $p |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( x x. (
    ( T - ( C x. x ) ) / ( 1 - ( T x. ( C x. x ) ) ) ) ) ) ` 0 ) = 0 ) $=
    wph cc0 vx cc0 c1 cabs cmin ccom cbl cfv co vx cv cT cC vx cv cmul co cmin
      co c1 cT cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cfv cc0
      cT cC cc0 cmul co cmin co c1 cT cC cc0 cmul co cmul co cmin co cdiv co
      cmul co cc0 wph vx cC cT cc0 rmblfn0.1 rmblfn0.2 rmblfn0.3 rmblfn0.4
      rmblfn0.5 cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0 a1i
      rmblfv wph cC cT rmblfn0.1 rmblfn0.2 rmblfn0.3 rmblfn0.4 rmblfn0.5 rmbl0
      eqtrd $.
$}

${
  $d x ph $.
  $d x R $.
  $d x C $.
  rmblb.1 $e |- ( ph -> R e. RR ) $.
  rmblb.2 $e |- ( ph -> 0 < R ) $.
  rmblb.3 $e |- ( ph -> R < 1 ) $.
  rmblb.4 $e |- ( ph -> C e. CC ) $.
  rmblb.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( For an omitted radius R the derivative at zero is exactly twice the
    square root of R divided by one plus R. $)
  rmbldvb $p |- ( ph -> ( ( CC _D ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> (
    x x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) / ( 1 - ( (
    ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) ) ` 0 ) = ( (
    2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) $=
    wph vx cC c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmblb.1
      rmblb.2 rmblb.3 rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co wph cR rmblb.1 rmblb.2 rmblb.3 rmrtrp rpge0d wph cR rmblb.1 rmblb.2
      rmblb.3 rmrate rmblb.4 rmblb.5 rmbldv $.
  $( The correction has positive derivative at the origin. $)
  rmbldvpos $p |- ( ph -> 0 < ( ( CC _D ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 )
    |-> ( x x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) / ( 1
    - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) ) ` 0 )
    ) $=
    wph cc0 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cc0 cc vx cc0 c1
      cabs cmin ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cdv co
      cfv clt wph cR rmblb.1 rmblb.2 rmblb.3 rmrtpos wph vx cC cR rmblb.1
      rmblb.2 rmblb.3 rmblb.4 rmblb.5 rmbldvb breqtrrd $.
  $( The correction has derivative strictly below one at the origin. $)
  rmbldvlt $p |- ( ph -> ( ( CC _D ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |->
    ( x x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) / ( 1 - (
    ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) ) ` 0 ) < 1
    ) $=
    wph cc0 cc vx cc0 c1 cabs cmin ccom cbl cfv co vx cv c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC vx cv cmul co cmin co c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmul co cmin co cdiv co
      cmul co cmpt cdv co cfv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      c1 clt wph vx cC cR rmblb.1 rmblb.2 rmblb.3 rmblb.4 rmblb.5 rmbldvb wph
      cR rmblb.1 rmblb.2 rmblb.3 rmrate eqbrtrd $.
$}
