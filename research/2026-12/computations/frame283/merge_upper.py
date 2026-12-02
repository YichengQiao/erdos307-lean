from pathlib import Path
def patch(code,cap):
    def sub(a,b):
        nonlocal code
        assert code.count(a)==1,a
        code=code.replace(a,b)
    setup=(Path(__file__).parent/'modular.hpp').read_text().replace('FRAME_SHELL_UPPER',str(cap)+'ULL')
    sub('void check_frame(',setup+'\nvoid check_frame(')
    sub('U mass=0, positive=0','U word=0, mass=0, positive=0')
    sub('mpz_class threshold(argv[3]);','mpz_class threshold(argv[3]); setup_mod(primes,std::stoull(argv[3]));')
    sub('std::vector<int> heads(buckets,-1);','std::vector<int> heads(8*buckets,-1);')
    sub('size_t k=size_t((mass-low)>>bucket_bits);','size_t k=8*size_t((mass-low)>>bucket_bits)+residue(mask);')
    sub('for (size_t k=from;k<=to;k++) {','unsigned right=residue(mask);\n                    for(unsigned target:permitted)for (size_t bucket=from;bucket<=to;bucket++){\n                        size_t k=8*bucket+((target-right)&7);')
    sub('if (dump_mass) hit.push_back(full);','if(!word_possible(full))continue;\n                            ++count.word;\n                            if (dump_mass) hit.push_back(full);')
    sub('band\\tmass\\tpositive','band\\tpermitted\\tword\\tpositive')
    sub("<<x.mass<<'\\t'<<x.positive","<<x.mass<<'\\t'<<x.word<<'\\t'<<x.positive")
    sub('total.mass+=x.mass;','total.word+=x.word;total.mass+=x.mass;')
    sub('<<" mass "<<total.mass','<<" mod8 "<<total.mass<<" word "<<total.word')
    return code

