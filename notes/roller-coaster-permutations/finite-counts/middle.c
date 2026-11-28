/* Compute the optimum and its multiplicity from two middle layers. */
#include <stdint.h>
#include <stddef.h>
extern void *calloc(size_t, size_t);
extern void free(void *);
extern int printf(const char *, ...);
extern int atoi(const char *);
extern void exit(int);
typedef uint32_t u32;
typedef uint64_t u64;
typedef struct {u32 *lo; unsigned char *hi;} Layer;
static u32 n,m,odd,size,halfmask;
static u64 full;
static u32 *rev,*ordinal,*by_count[19],freq[19];
static u64 *offset[19][2],length[19];
static void *alloc(u64 nbytes,u64 item) {
    void *p=calloc(nbytes,item);
    if(!p) {printf("Allocation failed\n"); exit(3);}
    return p;
}
static unsigned ones(u32 s) {return __builtin_popcount(s);}
static u32 bitnum(u32 bit) {return __builtin_ctz(bit);}
static inline u64 readv(Layer t,u64 i) {return t.lo[i]|((u64)t.hi[i]<<32);}
static inline u64 indexof(u32 k,u32 a,u32 b,u32 c) {
    return a<=b ? offset[k][c][b]+ordinal[a] : offset[k][c][a]+ordinal[b];
}
static inline u64 maskof(u32 a,u32 b,u32 c) {return a|((u64)c<<m)|((u64)rev[b]<<(m+odd));}
static inline u64 gain(u64 mask,u64 reversed,u32 pos) {
    u64 lmask=(1ULL<<pos)-1,rmask=(1ULL<<(n-1-pos))-1;
    u64 l=mask&lmask,r=reversed&rmask;
    return l*r+(lmask-l)*(rmask-r);
}
static void build_indices(void) {
    rev=alloc(size,sizeof(*rev)); ordinal=alloc(size,sizeof(*ordinal));
    for(u32 a=0;a<size;a++) {
        rev[a]=(rev[a>>1]>>1)|((a&1)<<(m-1));
        ordinal[a]=freq[ones(a)]++;
    }
    for(u32 w=0;w<=m;w++) by_count[w]=alloc(freq[w],sizeof(u32));
    for(u32 a=0;a<size;a++) by_count[ones(a)][ordinal[a]]=a;
    for(u32 k=0;k<=m;k++) {
        u32 seen[19]={0};
        u64 index=0;
        for(u32 c=0;c<=odd;c++) offset[k][c]=alloc(size,sizeof(u64));
        for(u32 b=0;b<size;b++) {
            u32 wb=ones(b); ++seen[wb];
            for(u32 c=0;c<=odd;c++) {
                offset[k][c][b]=index;
                if(k>=wb+c && k-wb-c<=m) index+=seen[k-wb-c];
            }
        }
        length[k]=index;
    }
}
static Layer best_layer(void) {
    Layer prev={0};
    for(u32 k=0;k<=m;k++) {
        Layer cur={alloc(length[k],4), alloc(length[k],1)};
        if(k) for(u32 b=0;b<size;b++) for(u32 c=0;c<=odd;c++) {
            int w=(int)k-(int)ones(b)-(int)c;
            if(w<0 || w>(int)m) continue;
            for(u32 i=0;i<freq[w];i++) {
                u32 a=by_count[w][i]; if(a>b) break;
                u64 mask=maskof(a,b,c), reversed=maskof(b,a,c);
                u64 best=0;
                for(u32 rest=a;rest;rest&=rest-1) {
                    u32 bit=rest&-rest;
                    u64 candidate=readv(prev,offset[k-1][c][b]+ordinal[a^bit])+gain(mask,reversed,bitnum(bit));
                    if(best<candidate) best=candidate;
                }
                for(u32 rest=b;rest;rest&=rest-1) {
                    u32 bit=rest&-rest;
                    u64 candidate=readv(prev,indexof(k-1,a,b^bit,c))+gain(reversed,mask,bitnum(bit));
                    if(best<candidate) best=candidate;
                }
                if(c) {
                    u64 candidate=readv(prev,offset[k-1][0][b]+i)+gain(mask,reversed,m);
                    if(best<candidate) best=candidate;
                }
                u64 idx=offset[k][c][b]+i;
                cur.lo[idx]=(u32)best;cur.hi[idx]=(unsigned char)(best>>32);
            }
        }
        free(prev.lo);free(prev.hi);prev=cur;
    }
    return prev;
}
static u64 half_paths(u64 allowed,u64 expected) {
    u32 pos[18],bits=0;
    for(u64 rest=allowed;rest;rest&=rest-1) pos[bits++]=__builtin_ctzll(rest);
    if(bits!=m) exit(5);
    u64 *v=alloc(size,sizeof(u64)),*ways=alloc(size,sizeof(u64));
    u64 *mask=alloc(size,8),*reversed=alloc(size,8);
    ways[0]=1;
    for(u32 s=1;s<size;s++) {
        u32 bit=s&-s,j=pos[bitnum(bit)];
        mask[s]=mask[s^bit]|(1ULL<<j); reversed[s]=reversed[s^bit]|(1ULL<<(n-1-j));
        for(u32 rest=s;rest;rest&=rest-1) {
            u32 t=rest&-rest,prev=s^t;
            u64 val=v[prev]+gain(mask[s],reversed[s],pos[bitnum(t)]);
            if(val>v[s]) {v[s]=val;ways[s]=ways[prev];}
            else if(val==v[s]) {if(ways[s]>UINT64_MAX-ways[prev]) exit(6);ways[s]+=ways[prev];}
        }
    }
    if(v[size-1]!=expected) exit(4);
    u64 ans=ways[size-1];
    free(v);free(ways);free(mask);free(reversed);return ans;
}
static u64 middle(Layer table,int counting,u64 target) {
    u64 answer=0;
    for(u32 b=0;b<size;b++) for(u32 c=0;c<=odd;c++) {
        int w=(int)m-(int)ones(b)-(int)c;
        if(w<0 || w>(int)m) continue;
        for(u32 i=0;i<freq[w];i++) {
            u32 a=by_count[w][i]; if(a>b) break;
            u64 mask=maskof(a,b,c), rest=~mask & full, reversed=maskof(b,a,c);
            u64 v=readv(table,offset[m][c][b]+i);
            do {
                u64 bit=odd?rest&-rest:0, comp=(~(mask|bit)) & full;
                u32 othera=comp&halfmask,otherb=rev[comp>>(m+odd)],otherc=odd& (comp>>m);
                u64 other=readv(table,indexof(m,othera,otherb,otherc));
                u64 total=v+other+(odd?gain(mask,reversed,__builtin_ctzll(bit)):0);
                if(!counting) {if(answer<total) answer=total;}
                else if(total==target) {
                    u64 l=half_paths(mask,v),r=half_paths(comp,other),mult=a==b?1:2;
                    if(r && (UINT64_MAX-answer)/mult/r<l) exit(6);
                    answer+=mult*l*r;
                }
                rest&=rest-1;
            } while(odd && rest);
        }
    }
    return answer;
}
int main(int argc,char **argv) {
    if(argc!=2) return 1;
    n=atoi(argv[1]);if(n<3||n>34)return 2;
    m=n/2;odd=n%2;size=1u<<m;halfmask=size-1;full=(1ULL<<n)-1;
    build_indices();
    Layer table=best_layer();
    u64 best=middle(table,0,0),count=middle(table,1,best);
    printf("%u %llu %llu\n",n,(unsigned long long)(best+(1ULL<<n)-1-n-n*(n-1)/2),(unsigned long long)count);
    return 0;
}
