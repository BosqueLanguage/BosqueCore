#pragma once

#include "../../common.h"

namespace ᐸRuntimeᐳ
{
	class PageTable {
	public:
#ifdef GC_VALIDATE
		// iterating over a vector is much easier than a page table as we would
		// need to do dfs and manually construct every address
		// if necessary we can manually implement an iterator that does this
		std::vector<void*> entries;
#endif
		PageTable();
		void insert(void* addr)
		{
			const uint64_t path = PageTable::path(addr);	
			if(this->last_insert_path == path) {
				const size_t idx = PageTable::index(addr, GC_BITS_IN_ADDR_FOR_PAGE);
				this->last_insert_page[idx] = (void*)1;
			}
			else {
				this->insertSlow(addr);
			}

			GC_IF_ENABLED(GC_VALIDATE, this->entries.push_back(addr));
		}
		bool contains(void* addr)
		{
			const uint64_t path = PageTable::path(addr);
			if(this->last_contains_path == path) {
				const size_t idx = PageTable::index(addr, GC_BITS_IN_ADDR_FOR_PAGE);
				return this->last_contains_page[idx] == (void*)1;
			}
			else {
				return this->containsSlow(addr);
			}
		}
	private:
		static constexpr size_t VIRTUAL_ADDR_SIZE = 48;
		static constexpr size_t VARIANT_ADDR_BITS = 
			VIRTUAL_ADDR_SIZE - GC_BITS_IN_ADDR_FOR_PAGE;

		// we store pointers at each index inside a page in the page table, so 
		// 2^(GC_BITS_IN_ADDR_FOR_PAGE - 3) would account for sizeof(void*) == 8 
		static constexpr size_t BITS_PER_LEVEL = GC_BITS_IN_ADDR_FOR_PAGE - 3;

		static constexpr size_t NLEVELS = 
			std::ceil((float)VARIANT_ADDR_BITS / (float)BITS_PER_LEVEL); 
		static constexpr uintptr_t MASK = (1 << BITS_PER_LEVEL) - 1;
	
		void** root;

		void** last_insert_page;
		void** last_contains_page;
		uint64_t last_insert_path;
		uint64_t last_contains_path;

		void insertSlow(void* addr);
		bool containsSlow(void* addr);

		static size_t index(void* addr, size_t shift) 
		{ 
			return ((uintptr_t)addr >> shift) & PageTable::MASK; 
		}
		static uint64_t path(void* addr)
		{
			return (uintptr_t)addr >> (GC_BITS_IN_ADDR_FOR_PAGE + PageTable::BITS_PER_LEVEL);
		}
	private:
		class LevelIterator {
		public: 
			void** itr;
			void** next;
			
			LevelIterator(void* _addr, void** start): 
				itr(start), next(nullptr),
				addr(_addr),
				shift(PageTable::VIRTUAL_ADDR_SIZE - PageTable::BITS_PER_LEVEL) 
			{
				assert(this->itr != nullptr);
				this->next = this->itr + PageTable::index(this->addr, this->shift);
			}
			bool done() const { return this->shift == GC_BITS_IN_ADDR_FOR_PAGE; }
			LevelIterator& operator++()
			{
				this->itr = (void**)*this->next; 
				this->shift -= PageTable::BITS_PER_LEVEL;
				this->next = this->itr + PageTable::index(this->addr, this->shift);
				return *this;
			}
		private:
			void* addr;
			int shift;
		};
	};
}
